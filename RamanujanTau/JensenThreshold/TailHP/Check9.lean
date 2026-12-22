import RamanujanTau.JensenThreshold.TailHP.Data9

namespace JensenThreshold.TailHP

/-- Default box used only as the `getD` fallback. -/
def dflt9 : BoxD := ⟨0, 1, 0, 1, []⟩

theorem all_of_getD9 {α : Type} (l : List α) (f : α → Bool) (d : α)
    (h : ∀ i < l.length, f (l.getD i d) = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

theorem box9_0 : checkBox 9 12 60 (boxes9.getD 0 dflt9) = true := by decide +kernel
theorem box9_1 : checkBox 9 12 60 (boxes9.getD 1 dflt9) = true := by decide +kernel
theorem box9_2 : checkBox 9 12 60 (boxes9.getD 2 dflt9) = true := by decide +kernel
theorem box9_3 : checkBox 9 12 60 (boxes9.getD 3 dflt9) = true := by decide +kernel
theorem box9_4 : checkBox 9 12 60 (boxes9.getD 4 dflt9) = true := by decide +kernel
theorem box9_5 : checkBox 9 12 60 (boxes9.getD 5 dflt9) = true := by decide +kernel
theorem box9_6 : checkBox 9 12 60 (boxes9.getD 6 dflt9) = true := by decide +kernel
theorem box9_7 : checkBox 9 12 60 (boxes9.getD 7 dflt9) = true := by decide +kernel
theorem box9_8 : checkBox 9 12 60 (boxes9.getD 8 dflt9) = true := by decide +kernel
theorem box9_9 : checkBox 9 12 60 (boxes9.getD 9 dflt9) = true := by decide +kernel
theorem box9_10 : checkBox 9 12 60 (boxes9.getD 10 dflt9) = true := by decide +kernel
theorem box9_11 : checkBox 9 12 60 (boxes9.getD 11 dflt9) = true := by decide +kernel
theorem box9_12 : checkBox 9 12 60 (boxes9.getD 12 dflt9) = true := by decide +kernel
theorem box9_13 : checkBox 9 12 60 (boxes9.getD 13 dflt9) = true := by decide +kernel
theorem box9_14 : checkBox 9 12 60 (boxes9.getD 14 dflt9) = true := by decide +kernel
theorem box9_15 : checkBox 9 12 60 (boxes9.getD 15 dflt9) = true := by decide +kernel
theorem box9_16 : checkBox 9 12 60 (boxes9.getD 16 dflt9) = true := by decide +kernel
theorem box9_17 : checkBox 9 12 60 (boxes9.getD 17 dflt9) = true := by decide +kernel
theorem box9_18 : checkBox 9 12 60 (boxes9.getD 18 dflt9) = true := by decide +kernel
theorem box9_19 : checkBox 9 12 60 (boxes9.getD 19 dflt9) = true := by decide +kernel
theorem box9_20 : checkBox 9 12 60 (boxes9.getD 20 dflt9) = true := by decide +kernel
theorem box9_21 : checkBox 9 12 60 (boxes9.getD 21 dflt9) = true := by decide +kernel
theorem box9_22 : checkBox 9 12 60 (boxes9.getD 22 dflt9) = true := by decide +kernel
theorem box9_23 : checkBox 9 12 60 (boxes9.getD 23 dflt9) = true := by decide +kernel
theorem box9_24 : checkBox 9 12 60 (boxes9.getD 24 dflt9) = true := by decide +kernel
theorem box9_25 : checkBox 9 12 60 (boxes9.getD 25 dflt9) = true := by decide +kernel
theorem box9_26 : checkBox 9 12 60 (boxes9.getD 26 dflt9) = true := by decide +kernel
theorem box9_27 : checkBox 9 12 60 (boxes9.getD 27 dflt9) = true := by decide +kernel
theorem box9_28 : checkBox 9 12 60 (boxes9.getD 28 dflt9) = true := by decide +kernel
theorem box9_29 : checkBox 9 12 60 (boxes9.getD 29 dflt9) = true := by decide +kernel
theorem box9_30 : checkBox 9 12 60 (boxes9.getD 30 dflt9) = true := by decide +kernel
theorem box9_31 : checkBox 9 12 60 (boxes9.getD 31 dflt9) = true := by decide +kernel
theorem box9_32 : checkBox 9 12 60 (boxes9.getD 32 dflt9) = true := by decide +kernel
theorem box9_33 : checkBox 9 12 60 (boxes9.getD 33 dflt9) = true := by decide +kernel
theorem box9_34 : checkBox 9 12 60 (boxes9.getD 34 dflt9) = true := by decide +kernel
theorem box9_35 : checkBox 9 12 60 (boxes9.getD 35 dflt9) = true := by decide +kernel
theorem box9_36 : checkBox 9 12 60 (boxes9.getD 36 dflt9) = true := by decide +kernel
theorem box9_37 : checkBox 9 12 60 (boxes9.getD 37 dflt9) = true := by decide +kernel
theorem box9_38 : checkBox 9 12 60 (boxes9.getD 38 dflt9) = true := by decide +kernel
theorem box9_39 : checkBox 9 12 60 (boxes9.getD 39 dflt9) = true := by decide +kernel
theorem box9_40 : checkBox 9 12 60 (boxes9.getD 40 dflt9) = true := by decide +kernel
theorem box9_41 : checkBox 9 12 60 (boxes9.getD 41 dflt9) = true := by decide +kernel
theorem box9_42 : checkBox 9 12 60 (boxes9.getD 42 dflt9) = true := by decide +kernel
theorem box9_43 : checkBox 9 12 60 (boxes9.getD 43 dflt9) = true := by decide +kernel
theorem box9_44 : checkBox 9 12 60 (boxes9.getD 44 dflt9) = true := by decide +kernel
theorem box9_45 : checkBox 9 12 60 (boxes9.getD 45 dflt9) = true := by decide +kernel
theorem box9_46 : checkBox 9 12 60 (boxes9.getD 46 dflt9) = true := by decide +kernel
theorem box9_47 : checkBox 9 12 60 (boxes9.getD 47 dflt9) = true := by decide +kernel
theorem box9_48 : checkBox 9 12 60 (boxes9.getD 48 dflt9) = true := by decide +kernel
theorem box9_49 : checkBox 9 12 60 (boxes9.getD 49 dflt9) = true := by decide +kernel
theorem box9_50 : checkBox 9 12 60 (boxes9.getD 50 dflt9) = true := by decide +kernel
theorem box9_51 : checkBox 9 12 60 (boxes9.getD 51 dflt9) = true := by decide +kernel
theorem box9_52 : checkBox 9 12 60 (boxes9.getD 52 dflt9) = true := by decide +kernel
theorem box9_53 : checkBox 9 12 60 (boxes9.getD 53 dflt9) = true := by decide +kernel
theorem box9_54 : checkBox 9 12 60 (boxes9.getD 54 dflt9) = true := by decide +kernel
theorem box9_55 : checkBox 9 12 60 (boxes9.getD 55 dflt9) = true := by decide +kernel
theorem box9_56 : checkBox 9 12 60 (boxes9.getD 56 dflt9) = true := by decide +kernel
theorem box9_57 : checkBox 9 12 60 (boxes9.getD 57 dflt9) = true := by decide +kernel

theorem boxes9_len : boxes9.length = 58 := by decide +kernel

theorem boxes9_ok : boxes9.all (checkBox 9 12 60) = true := by
  refine all_of_getD9 _ _ dflt9 ?_
  intro i hi
  rw [boxes9_len] at hi
  match i, hi with
  | 0, _ => exact box9_0
  | 1, _ => exact box9_1
  | 2, _ => exact box9_2
  | 3, _ => exact box9_3
  | 4, _ => exact box9_4
  | 5, _ => exact box9_5
  | 6, _ => exact box9_6
  | 7, _ => exact box9_7
  | 8, _ => exact box9_8
  | 9, _ => exact box9_9
  | 10, _ => exact box9_10
  | 11, _ => exact box9_11
  | 12, _ => exact box9_12
  | 13, _ => exact box9_13
  | 14, _ => exact box9_14
  | 15, _ => exact box9_15
  | 16, _ => exact box9_16
  | 17, _ => exact box9_17
  | 18, _ => exact box9_18
  | 19, _ => exact box9_19
  | 20, _ => exact box9_20
  | 21, _ => exact box9_21
  | 22, _ => exact box9_22
  | 23, _ => exact box9_23
  | 24, _ => exact box9_24
  | 25, _ => exact box9_25
  | 26, _ => exact box9_26
  | 27, _ => exact box9_27
  | 28, _ => exact box9_28
  | 29, _ => exact box9_29
  | 30, _ => exact box9_30
  | 31, _ => exact box9_31
  | 32, _ => exact box9_32
  | 33, _ => exact box9_33
  | 34, _ => exact box9_34
  | 35, _ => exact box9_35
  | 36, _ => exact box9_36
  | 37, _ => exact box9_37
  | 38, _ => exact box9_38
  | 39, _ => exact box9_39
  | 40, _ => exact box9_40
  | 41, _ => exact box9_41
  | 42, _ => exact box9_42
  | 43, _ => exact box9_43
  | 44, _ => exact box9_44
  | 45, _ => exact box9_45
  | 46, _ => exact box9_46
  | 47, _ => exact box9_47
  | 48, _ => exact box9_48
  | 49, _ => exact box9_49
  | 50, _ => exact box9_50
  | 51, _ => exact box9_51
  | 52, _ => exact box9_52
  | 53, _ => exact box9_53
  | 54, _ => exact box9_54
  | 55, _ => exact box9_55
  | 56, _ => exact box9_56
  | 57, _ => exact box9_57
  | n + 58, h => exact absurd h (by omega)

theorem cover9_ok : coverOK boxes9 tmax9 = true := by decide +kernel

end JensenThreshold.TailHP
