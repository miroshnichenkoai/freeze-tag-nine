"""Print the FreezeTag files in the import closure of the given root modules (paths relative to the project)."""
import re
import sys
from pathlib import Path

root_dir = Path(sys.argv[1])
todo = list(sys.argv[2:])
seen: set[str] = set()
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    text = (root_dir / (m.replace(".", "/") + ".lean")).read_text()
    for imp in re.findall(r"^import\s+(\S+)", text, re.M):
        if imp.startswith("FreezeTag."):
            todo.append(imp)
for m in sorted(seen):
    print(m.replace(".", "/") + ".lean")
