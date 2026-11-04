import sys
k=int(sys.argv[1])
fs=[f"f{i}" for i in range(k)]
decl="\n".join(f"  state {f} : Bool := false" for f in fs)
rules="\n".join(f"    {f} := !{f}" for f in fs)
print(f"""
resource F{k} where
  interface A : Go => Done Bool
{decl}
  rule go: on A.Go do
{rules}
    reply A.Done f0
""")
