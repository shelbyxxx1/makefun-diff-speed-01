const KEEP = '=';
const DELETE = '-';
const INSERT = '+';
const CONTEXT = 3;

function tokenize(text) {
  const lines = [];
  let start = 0;
  let end;
  while ((end = text.indexOf('\n', start)) !== -1) {
    lines.push(text.slice(start, end + 1));
    start = end + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

function intern(lines, ids, nextId) {
  const encoded = new Int32Array(lines.length);
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    let id = ids.get(line);
    if (id === undefined) {
      id = nextId.value++;
      ids.set(line, id);
    }
    encoded[i] = id;
  }
  return encoded;
}

function appendRun(runs, kind, count) {
  if (count === 0) return;
  const last = runs[runs.length - 1];
  if (last !== undefined && last.kind === kind) last.count += count;
  else runs.push({ kind, count });
}

function editRuns(oldIds, newIds) {
  const oldLength = oldIds.length;
  const newLength = newIds.length;
  let x = 0;
  while (x < oldLength && x < newLength && oldIds[x] === newIds[x]) x++;

  const trace = [Int32Array.of(x)];
  if (x === oldLength && x === newLength) return [];

  let endDepth = -1;
  outer: for (let depth = 1; depth <= oldLength + newLength; depth++) {
    const previous = trace[depth - 1];
    const row = new Int32Array(depth + 1);
    row.fill(-1);
    for (let index = 0; index <= depth; index++) {
      const diagonal = -depth + 2 * index;
      const deletionX = index > 0 ? previous[index - 1] : -1;
      const insertionX = index < depth ? previous[index] : -1;
      const canDelete = deletionX >= 0 && deletionX < oldLength;
      const canInsert = insertionX >= 0 && insertionX - diagonal <= newLength;
      if (!canDelete && !canInsert) continue;

      if (canDelete && (!canInsert || deletionX + 1 >= insertionX)) x = deletionX + 1;
      else x = insertionX;
      let y = x - diagonal;
      while (x < oldLength && y < newLength && oldIds[x] === newIds[y]) {
        x++;
        y++;
      }
      row[index] = x;
      if (x === oldLength && y === newLength) {
        trace.push(row);
        endDepth = depth;
        break outer;
      }
    }
    trace.push(row);
  }

  if (endDepth < 0) throw new Error('diff search ended without reaching both texts');

  const reversed = [];
  let y = newLength;
  for (let depth = endDepth; depth > 0; depth--) {
    const diagonal = x - y;
    const index = (diagonal + depth) / 2;
    const previous = trace[depth - 1];
    const deletionX = index > 0 ? previous[index - 1] : -1;
    const insertionX = index < depth ? previous[index] : -1;
    const canDelete = deletionX >= 0 && deletionX < oldLength;
    const canInsert = insertionX >= 0 && insertionX - diagonal <= newLength;
    const takeDeletion = canDelete && (!canInsert || deletionX + 1 >= insertionX);
    const startX = takeDeletion ? deletionX + 1 : insertionX;
    const startY = startX - diagonal;

    appendRun(reversed, KEEP, x - startX);
    if (takeDeletion) {
      appendRun(reversed, DELETE, 1);
      x = deletionX;
      y = deletionX - (diagonal - 1);
    } else {
      appendRun(reversed, INSERT, 1);
      x = insertionX;
      y = insertionX - (diagonal + 1);
    }
    if (y !== startY - (takeDeletion ? 0 : 1)) {
      throw new Error('diff backtracking left the selected path');
    }
  }
  appendRun(reversed, KEEP, x);
  reversed.reverse();
  return reversed;
}

function writeLine(out, op, lines, index) {
  const line = lines[index];
  if (line.endsWith('\n')) out.push(op, line);
  else out.push(op, line, '\n%\n');
}

function diffPatch(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }

  const oldLines = tokenize(input.old);
  const newLines = tokenize(input.new);
  const oldCount = oldLines.length;
  const newCount = newLines.length;
  const lineIds = new Map();
  const nextId = { value: 0 };
  const oldIds = intern(oldLines, lineIds, nextId);
  const newIds = intern(newLines, lineIds, nextId);

  let prefix = 0;
  while (prefix < oldCount && prefix < newCount && oldIds[prefix] === newIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < oldCount - prefix && suffix < newCount - prefix && oldIds[oldCount - 1 - suffix] === newIds[newCount - 1 - suffix]) suffix++;

  const runs = [];
  appendRun(runs, KEEP, prefix);
  const middle = editRuns(oldIds.subarray(prefix, oldCount - suffix), newIds.subarray(prefix, newCount - suffix));
  for (const run of middle) appendRun(runs, run.kind, run.count);
  appendRun(runs, KEEP, suffix);

  const changes = [];
  let oldPos = 0;
  let newPos = 0;
  let deleted = 0;
  let inserted = 0;
  let change = null;
  for (const run of runs) {
    if (run.kind === KEEP) {
      oldPos += run.count;
      newPos += run.count;
      change = null;
      continue;
    }
    if (change === null) {
      change = { oldPos, newPos, deletions: 0, insertions: 0 };
      changes.push(change);
    }
    if (run.kind === DELETE) {
      change.deletions += run.count;
      oldPos += run.count;
      deleted += run.count;
    } else {
      change.insertions += run.count;
      newPos += run.count;
      inserted += run.count;
    }
  }

  const hunks = [];
  for (const item of changes) {
    const hunk = hunks[hunks.length - 1];
    const previousChange = hunk === undefined ? undefined : hunk[hunk.length - 1];
    if (previousChange !== undefined && item.oldPos - (previousChange.oldPos + previousChange.deletions) <= 2 * CONTEXT) hunk.push(item);
    else hunks.push([item]);
  }

  const out = [`makefun-diff/1 old=${oldCount} new=${newCount} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const hunk of hunks) {
    const first = hunk[0];
    const last = hunk[hunk.length - 1];
    const oldStart = Math.max(0, first.oldPos - CONTEXT);
    const newStart = first.newPos - (first.oldPos - oldStart);
    const after = Math.min(CONTEXT, oldCount - (last.oldPos + last.deletions));
    const oldEnd = last.oldPos + last.deletions + after;
    const newEnd = last.newPos + last.insertions + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const item of hunk) {
      for (; at < item.oldPos; at++) writeLine(out, KEEP, oldLines, at);
      for (let i = 0; i < item.deletions; i++) writeLine(out, DELETE, oldLines, item.oldPos + i);
      for (let i = 0; i < item.insertions; i++) writeLine(out, INSERT, newLines, item.newPos + i);
      at = item.oldPos + item.deletions;
    }
    for (; at < oldEnd; at++) writeLine(out, KEEP, oldLines, at);
  }
  return out.join('');
}

export function run(input) {
  return diffPatch(input);
}
