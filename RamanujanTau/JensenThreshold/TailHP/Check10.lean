import RamanujanTau.JensenThreshold.TailHP.Data10

namespace JensenThreshold.TailHP

/-- Default box used only as the `getD` fallback. -/
def dflt10 : BoxD := ⟨0, 1, 0, 1, []⟩

theorem all_of_getD10 {α : Type} (l : List α) (f : α → Bool) (d : α)
    (h : ∀ i < l.length, f (l.getD i d) = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

theorem box10_0 : checkBox 10 13 60 (boxes10.getD 0 dflt10) = true := by decide +kernel
theorem box10_1 : checkBox 10 13 60 (boxes10.getD 1 dflt10) = true := by decide +kernel
theorem box10_2 : checkBox 10 13 60 (boxes10.getD 2 dflt10) = true := by decide +kernel
theorem box10_3 : checkBox 10 13 60 (boxes10.getD 3 dflt10) = true := by decide +kernel
theorem box10_4 : checkBox 10 13 60 (boxes10.getD 4 dflt10) = true := by decide +kernel
theorem box10_5 : checkBox 10 13 60 (boxes10.getD 5 dflt10) = true := by decide +kernel
theorem box10_6 : checkBox 10 13 60 (boxes10.getD 6 dflt10) = true := by decide +kernel
theorem box10_7 : checkBox 10 13 60 (boxes10.getD 7 dflt10) = true := by decide +kernel
theorem box10_8 : checkBox 10 13 60 (boxes10.getD 8 dflt10) = true := by decide +kernel
theorem box10_9 : checkBox 10 13 60 (boxes10.getD 9 dflt10) = true := by decide +kernel
theorem box10_10 : checkBox 10 13 60 (boxes10.getD 10 dflt10) = true := by decide +kernel
theorem box10_11 : checkBox 10 13 60 (boxes10.getD 11 dflt10) = true := by decide +kernel
theorem box10_12 : checkBox 10 13 60 (boxes10.getD 12 dflt10) = true := by decide +kernel
theorem box10_13 : checkBox 10 13 60 (boxes10.getD 13 dflt10) = true := by decide +kernel
theorem box10_14 : checkBox 10 13 60 (boxes10.getD 14 dflt10) = true := by decide +kernel
theorem box10_15 : checkBox 10 13 60 (boxes10.getD 15 dflt10) = true := by decide +kernel
theorem box10_16 : checkBox 10 13 60 (boxes10.getD 16 dflt10) = true := by decide +kernel
theorem box10_17 : checkBox 10 13 60 (boxes10.getD 17 dflt10) = true := by decide +kernel
theorem box10_18 : checkBox 10 13 60 (boxes10.getD 18 dflt10) = true := by decide +kernel
theorem box10_19 : checkBox 10 13 60 (boxes10.getD 19 dflt10) = true := by decide +kernel
theorem box10_20 : checkBox 10 13 60 (boxes10.getD 20 dflt10) = true := by decide +kernel
theorem box10_21 : checkBox 10 13 60 (boxes10.getD 21 dflt10) = true := by decide +kernel
theorem box10_22 : checkBox 10 13 60 (boxes10.getD 22 dflt10) = true := by decide +kernel
theorem box10_23 : checkBox 10 13 60 (boxes10.getD 23 dflt10) = true := by decide +kernel
theorem box10_24 : checkBox 10 13 60 (boxes10.getD 24 dflt10) = true := by decide +kernel
theorem box10_25 : checkBox 10 13 60 (boxes10.getD 25 dflt10) = true := by decide +kernel
theorem box10_26 : checkBox 10 13 60 (boxes10.getD 26 dflt10) = true := by decide +kernel
theorem box10_27 : checkBox 10 13 60 (boxes10.getD 27 dflt10) = true := by decide +kernel
theorem box10_28 : checkBox 10 13 60 (boxes10.getD 28 dflt10) = true := by decide +kernel
theorem box10_29 : checkBox 10 13 60 (boxes10.getD 29 dflt10) = true := by decide +kernel
theorem box10_30 : checkBox 10 13 60 (boxes10.getD 30 dflt10) = true := by decide +kernel
theorem box10_31 : checkBox 10 13 60 (boxes10.getD 31 dflt10) = true := by decide +kernel
theorem box10_32 : checkBox 10 13 60 (boxes10.getD 32 dflt10) = true := by decide +kernel
theorem box10_33 : checkBox 10 13 60 (boxes10.getD 33 dflt10) = true := by decide +kernel
theorem box10_34 : checkBox 10 13 60 (boxes10.getD 34 dflt10) = true := by decide +kernel
theorem box10_35 : checkBox 10 13 60 (boxes10.getD 35 dflt10) = true := by decide +kernel
theorem box10_36 : checkBox 10 13 60 (boxes10.getD 36 dflt10) = true := by decide +kernel
theorem box10_37 : checkBox 10 13 60 (boxes10.getD 37 dflt10) = true := by decide +kernel
theorem box10_38 : checkBox 10 13 60 (boxes10.getD 38 dflt10) = true := by decide +kernel
theorem box10_39 : checkBox 10 13 60 (boxes10.getD 39 dflt10) = true := by decide +kernel
theorem box10_40 : checkBox 10 13 60 (boxes10.getD 40 dflt10) = true := by decide +kernel
theorem box10_41 : checkBox 10 13 60 (boxes10.getD 41 dflt10) = true := by decide +kernel
theorem box10_42 : checkBox 10 13 60 (boxes10.getD 42 dflt10) = true := by decide +kernel
theorem box10_43 : checkBox 10 13 60 (boxes10.getD 43 dflt10) = true := by decide +kernel
theorem box10_44 : checkBox 10 13 60 (boxes10.getD 44 dflt10) = true := by decide +kernel
theorem box10_45 : checkBox 10 13 60 (boxes10.getD 45 dflt10) = true := by decide +kernel
theorem box10_46 : checkBox 10 13 60 (boxes10.getD 46 dflt10) = true := by decide +kernel
theorem box10_47 : checkBox 10 13 60 (boxes10.getD 47 dflt10) = true := by decide +kernel
theorem box10_48 : checkBox 10 13 60 (boxes10.getD 48 dflt10) = true := by decide +kernel
theorem box10_49 : checkBox 10 13 60 (boxes10.getD 49 dflt10) = true := by decide +kernel
theorem box10_50 : checkBox 10 13 60 (boxes10.getD 50 dflt10) = true := by decide +kernel
theorem box10_51 : checkBox 10 13 60 (boxes10.getD 51 dflt10) = true := by decide +kernel
theorem box10_52 : checkBox 10 13 60 (boxes10.getD 52 dflt10) = true := by decide +kernel
theorem box10_53 : checkBox 10 13 60 (boxes10.getD 53 dflt10) = true := by decide +kernel
theorem box10_54 : checkBox 10 13 60 (boxes10.getD 54 dflt10) = true := by decide +kernel
theorem box10_55 : checkBox 10 13 60 (boxes10.getD 55 dflt10) = true := by decide +kernel
theorem box10_56 : checkBox 10 13 60 (boxes10.getD 56 dflt10) = true := by decide +kernel
theorem box10_57 : checkBox 10 13 60 (boxes10.getD 57 dflt10) = true := by decide +kernel
theorem box10_58 : checkBox 10 13 60 (boxes10.getD 58 dflt10) = true := by decide +kernel
theorem box10_59 : checkBox 10 13 60 (boxes10.getD 59 dflt10) = true := by decide +kernel
theorem box10_60 : checkBox 10 13 60 (boxes10.getD 60 dflt10) = true := by decide +kernel
theorem box10_61 : checkBox 10 13 60 (boxes10.getD 61 dflt10) = true := by decide +kernel
theorem box10_62 : checkBox 10 13 60 (boxes10.getD 62 dflt10) = true := by decide +kernel
theorem box10_63 : checkBox 10 13 60 (boxes10.getD 63 dflt10) = true := by decide +kernel
theorem box10_64 : checkBox 10 13 60 (boxes10.getD 64 dflt10) = true := by decide +kernel
theorem box10_65 : checkBox 10 13 60 (boxes10.getD 65 dflt10) = true := by decide +kernel
theorem box10_66 : checkBox 10 13 60 (boxes10.getD 66 dflt10) = true := by decide +kernel
theorem box10_67 : checkBox 10 13 60 (boxes10.getD 67 dflt10) = true := by decide +kernel
theorem box10_68 : checkBox 10 13 60 (boxes10.getD 68 dflt10) = true := by decide +kernel
theorem box10_69 : checkBox 10 13 60 (boxes10.getD 69 dflt10) = true := by decide +kernel
theorem box10_70 : checkBox 10 13 60 (boxes10.getD 70 dflt10) = true := by decide +kernel
theorem box10_71 : checkBox 10 13 60 (boxes10.getD 71 dflt10) = true := by decide +kernel
theorem box10_72 : checkBox 10 13 60 (boxes10.getD 72 dflt10) = true := by decide +kernel
theorem box10_73 : checkBox 10 13 60 (boxes10.getD 73 dflt10) = true := by decide +kernel
theorem box10_74 : checkBox 10 13 60 (boxes10.getD 74 dflt10) = true := by decide +kernel
theorem box10_75 : checkBox 10 13 60 (boxes10.getD 75 dflt10) = true := by decide +kernel
theorem box10_76 : checkBox 10 13 60 (boxes10.getD 76 dflt10) = true := by decide +kernel
theorem box10_77 : checkBox 10 13 60 (boxes10.getD 77 dflt10) = true := by decide +kernel
theorem box10_78 : checkBox 10 13 60 (boxes10.getD 78 dflt10) = true := by decide +kernel
theorem box10_79 : checkBox 10 13 60 (boxes10.getD 79 dflt10) = true := by decide +kernel
theorem box10_80 : checkBox 10 13 60 (boxes10.getD 80 dflt10) = true := by decide +kernel
theorem box10_81 : checkBox 10 13 60 (boxes10.getD 81 dflt10) = true := by decide +kernel
theorem box10_82 : checkBox 10 13 60 (boxes10.getD 82 dflt10) = true := by decide +kernel
theorem box10_83 : checkBox 10 13 60 (boxes10.getD 83 dflt10) = true := by decide +kernel
theorem box10_84 : checkBox 10 13 60 (boxes10.getD 84 dflt10) = true := by decide +kernel
theorem box10_85 : checkBox 10 13 60 (boxes10.getD 85 dflt10) = true := by decide +kernel
theorem box10_86 : checkBox 10 13 60 (boxes10.getD 86 dflt10) = true := by decide +kernel
theorem box10_87 : checkBox 10 13 60 (boxes10.getD 87 dflt10) = true := by decide +kernel
theorem box10_88 : checkBox 10 13 60 (boxes10.getD 88 dflt10) = true := by decide +kernel
theorem box10_89 : checkBox 10 13 60 (boxes10.getD 89 dflt10) = true := by decide +kernel
theorem box10_90 : checkBox 10 13 60 (boxes10.getD 90 dflt10) = true := by decide +kernel
theorem box10_91 : checkBox 10 13 60 (boxes10.getD 91 dflt10) = true := by decide +kernel
theorem box10_92 : checkBox 10 13 60 (boxes10.getD 92 dflt10) = true := by decide +kernel
theorem box10_93 : checkBox 10 13 60 (boxes10.getD 93 dflt10) = true := by decide +kernel
theorem box10_94 : checkBox 10 13 60 (boxes10.getD 94 dflt10) = true := by decide +kernel

theorem boxes10_len : boxes10.length = 95 := by decide +kernel

theorem boxes10_ok : boxes10.all (checkBox 10 13 60) = true := by
  refine all_of_getD10 _ _ dflt10 ?_
  intro i hi
  rw [boxes10_len] at hi
  match i, hi with
  | 0, _ => exact box10_0
  | 1, _ => exact box10_1
  | 2, _ => exact box10_2
  | 3, _ => exact box10_3
  | 4, _ => exact box10_4
  | 5, _ => exact box10_5
  | 6, _ => exact box10_6
  | 7, _ => exact box10_7
  | 8, _ => exact box10_8
  | 9, _ => exact box10_9
  | 10, _ => exact box10_10
  | 11, _ => exact box10_11
  | 12, _ => exact box10_12
  | 13, _ => exact box10_13
  | 14, _ => exact box10_14
  | 15, _ => exact box10_15
  | 16, _ => exact box10_16
  | 17, _ => exact box10_17
  | 18, _ => exact box10_18
  | 19, _ => exact box10_19
  | 20, _ => exact box10_20
  | 21, _ => exact box10_21
  | 22, _ => exact box10_22
  | 23, _ => exact box10_23
  | 24, _ => exact box10_24
  | 25, _ => exact box10_25
  | 26, _ => exact box10_26
  | 27, _ => exact box10_27
  | 28, _ => exact box10_28
  | 29, _ => exact box10_29
  | 30, _ => exact box10_30
  | 31, _ => exact box10_31
  | 32, _ => exact box10_32
  | 33, _ => exact box10_33
  | 34, _ => exact box10_34
  | 35, _ => exact box10_35
  | 36, _ => exact box10_36
  | 37, _ => exact box10_37
  | 38, _ => exact box10_38
  | 39, _ => exact box10_39
  | 40, _ => exact box10_40
  | 41, _ => exact box10_41
  | 42, _ => exact box10_42
  | 43, _ => exact box10_43
  | 44, _ => exact box10_44
  | 45, _ => exact box10_45
  | 46, _ => exact box10_46
  | 47, _ => exact box10_47
  | 48, _ => exact box10_48
  | 49, _ => exact box10_49
  | 50, _ => exact box10_50
  | 51, _ => exact box10_51
  | 52, _ => exact box10_52
  | 53, _ => exact box10_53
  | 54, _ => exact box10_54
  | 55, _ => exact box10_55
  | 56, _ => exact box10_56
  | 57, _ => exact box10_57
  | 58, _ => exact box10_58
  | 59, _ => exact box10_59
  | 60, _ => exact box10_60
  | 61, _ => exact box10_61
  | 62, _ => exact box10_62
  | 63, _ => exact box10_63
  | 64, _ => exact box10_64
  | 65, _ => exact box10_65
  | 66, _ => exact box10_66
  | 67, _ => exact box10_67
  | 68, _ => exact box10_68
  | 69, _ => exact box10_69
  | 70, _ => exact box10_70
  | 71, _ => exact box10_71
  | 72, _ => exact box10_72
  | 73, _ => exact box10_73
  | 74, _ => exact box10_74
  | 75, _ => exact box10_75
  | 76, _ => exact box10_76
  | 77, _ => exact box10_77
  | 78, _ => exact box10_78
  | 79, _ => exact box10_79
  | 80, _ => exact box10_80
  | 81, _ => exact box10_81
  | 82, _ => exact box10_82
  | 83, _ => exact box10_83
  | 84, _ => exact box10_84
  | 85, _ => exact box10_85
  | 86, _ => exact box10_86
  | 87, _ => exact box10_87
  | 88, _ => exact box10_88
  | 89, _ => exact box10_89
  | 90, _ => exact box10_90
  | 91, _ => exact box10_91
  | 92, _ => exact box10_92
  | 93, _ => exact box10_93
  | 94, _ => exact box10_94
  | n + 95, h => exact absurd h (by omega)

theorem cover10_ok : coverOK boxes10 tmax10 = true := by decide +kernel

end JensenThreshold.TailHP
