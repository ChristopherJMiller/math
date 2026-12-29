"""Check that published Lean links and binding bodies still agree with the source."""
import re
from pathlib import Path

lean = Path("lean")
targets = set()
for doc in ("README.md", "STATEMENTS.md"):
    for line in (lean / doc).read_text().splitlines():
        links = re.findall(r'\[`([^`]+)`\]\((.*?\.lean)#L(\d+)\)', line)
        if not links:
            continue
        for name, file, number in links:
            lines = (lean / file).read_text().splitlines()
            if name.split(".")[-1] not in lines[int(number) - 1]:
                raise ValueError((doc, name, file, number))
        if doc == "STATEMENTS.md":
            (statement, a, _), (proof, b, _), (binding, c, k) = links
            text = " ".join(lines[int(k) - 1:int(k) + 4])
            if not (a == b == c and "AgohLock." + statement in text
                    and proof in text and "#print axioms" in text
                    and text.count(binding) >= 2):
                raise ValueError((statement, proof, binding))
            targets.add((c, binding))
commands = {(f.name, x.split(".")[-1]) for f in lean.glob("*.lean")
            for x in re.findall(r"^#print axioms (\S+)", f.read_text(), re.M)}
if targets != commands:
    raise ValueError(targets ^ commands)
print(f"{len(targets)} statement links and binding references matched")
