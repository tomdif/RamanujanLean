"""Write the per-box kernel check Check{d}.lean for the tail boxes of degree d.

    python3 gen_check.py d

One `decide +kernel` theorem per box, then `boxes{d}_ok` from them. A single `decide +kernel` over the whole list
(`boxes{d}.all (checkBox ..) = true`) is far slower: degree 9 ran for over 4.5 hours without finishing, while
the 58 per-box checks take about 15 minutes in total."""
import sys, re
d = int(sys.argv[1]); K = d + 3; N = 60
NS = 'TailHP' if d >= 9 else 'Tail'
base = '../../RamanujanTau/JensenThreshold/%s/' % NS
nb = len(re.findall('⟨', open(base + 'Data%d.lean' % d).read()))
L = [f"import RamanujanTau.JensenThreshold.{NS}.Data{d}", "", f"namespace JensenThreshold.{NS}", "",
     "/-- Default box used only as the `getD` fallback. -/",
     f"def dflt{d} : BoxD := ⟨0, 1, 0, 1, []⟩", "",
     f"theorem all_of_getD{d} {{α : Type}} (l : List α) (f : α → Bool) (d : α)",
     "    (h : ∀ i < l.length, f (l.getD i d) = true) : l.all f = true := by",
     "  rw [List.all_eq_true]",
     "  intro x hx",
     "  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx",
     "  have := h i hi",
     "  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this", ""]
L += [f"theorem box{d}_{i} : checkBox {d} {K} {N} (boxes{d}.getD {i} dflt{d}) = true := by decide +kernel"
      for i in range(nb)]
L += ["", f"theorem boxes{d}_len : boxes{d}.length = {nb} := by decide +kernel", "",
      f"theorem boxes{d}_ok : boxes{d}.all (checkBox {d} {K} {N}) = true := by",
      f"  refine all_of_getD{d} _ _ dflt{d} ?_",
      "  intro i hi",
      f"  rw [boxes{d}_len] at hi",
      "  match i, hi with"]
L += [f"  | {i}, _ => exact box{d}_{i}" for i in range(nb)]
L += [f"  | n + {nb}, h => exact absurd h (by omega)", "",
      f"theorem cover{d}_ok : coverOK boxes{d} tmax{d} = true := by decide +kernel", "",
      f"end JensenThreshold.{NS}", ""]
open(base + 'Check%d.lean' % d, 'w').write("\n".join(L))
print('wrote', base + 'Check%d.lean' % d, nb, 'boxes')
