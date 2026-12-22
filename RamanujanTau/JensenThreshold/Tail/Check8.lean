/-
Kernel checks of the degree-8 tail certificate (light imports: no real analysis is loaded here).
-/
import RamanujanTau.JensenThreshold.Tail.Data8

namespace JensenThreshold.Tail

theorem boxes8_ok : boxes8.all (checkBox 8 11 60) = true := by decide +kernel

theorem cover8_ok : coverOK boxes8 tmax8 = true := by decide +kernel

end JensenThreshold.Tail
