import RamanujanTau.JensenThreshold.TailHP.Data11

namespace JensenThreshold.TailHP

/-- Default box used only as the `getD` fallback. -/
def dflt11 : BoxD := ⟨0, 1, 0, 1, []⟩

theorem all_of_getD11 {α : Type} (l : List α) (f : α → Bool) (d : α)
    (h : ∀ i < l.length, f (l.getD i d) = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

theorem box11_0 : checkBox 11 14 60 (boxes11.getD 0 dflt11) = true := by decide +kernel
theorem box11_1 : checkBox 11 14 60 (boxes11.getD 1 dflt11) = true := by decide +kernel
theorem box11_2 : checkBox 11 14 60 (boxes11.getD 2 dflt11) = true := by decide +kernel
theorem box11_3 : checkBox 11 14 60 (boxes11.getD 3 dflt11) = true := by decide +kernel
theorem box11_4 : checkBox 11 14 60 (boxes11.getD 4 dflt11) = true := by decide +kernel
theorem box11_5 : checkBox 11 14 60 (boxes11.getD 5 dflt11) = true := by decide +kernel
theorem box11_6 : checkBox 11 14 60 (boxes11.getD 6 dflt11) = true := by decide +kernel
theorem box11_7 : checkBox 11 14 60 (boxes11.getD 7 dflt11) = true := by decide +kernel
theorem box11_8 : checkBox 11 14 60 (boxes11.getD 8 dflt11) = true := by decide +kernel
theorem box11_9 : checkBox 11 14 60 (boxes11.getD 9 dflt11) = true := by decide +kernel
theorem box11_10 : checkBox 11 14 60 (boxes11.getD 10 dflt11) = true := by decide +kernel
theorem box11_11 : checkBox 11 14 60 (boxes11.getD 11 dflt11) = true := by decide +kernel
theorem box11_12 : checkBox 11 14 60 (boxes11.getD 12 dflt11) = true := by decide +kernel
theorem box11_13 : checkBox 11 14 60 (boxes11.getD 13 dflt11) = true := by decide +kernel
theorem box11_14 : checkBox 11 14 60 (boxes11.getD 14 dflt11) = true := by decide +kernel
theorem box11_15 : checkBox 11 14 60 (boxes11.getD 15 dflt11) = true := by decide +kernel
theorem box11_16 : checkBox 11 14 60 (boxes11.getD 16 dflt11) = true := by decide +kernel
theorem box11_17 : checkBox 11 14 60 (boxes11.getD 17 dflt11) = true := by decide +kernel
theorem box11_18 : checkBox 11 14 60 (boxes11.getD 18 dflt11) = true := by decide +kernel
theorem box11_19 : checkBox 11 14 60 (boxes11.getD 19 dflt11) = true := by decide +kernel
theorem box11_20 : checkBox 11 14 60 (boxes11.getD 20 dflt11) = true := by decide +kernel
theorem box11_21 : checkBox 11 14 60 (boxes11.getD 21 dflt11) = true := by decide +kernel
theorem box11_22 : checkBox 11 14 60 (boxes11.getD 22 dflt11) = true := by decide +kernel
theorem box11_23 : checkBox 11 14 60 (boxes11.getD 23 dflt11) = true := by decide +kernel
theorem box11_24 : checkBox 11 14 60 (boxes11.getD 24 dflt11) = true := by decide +kernel
theorem box11_25 : checkBox 11 14 60 (boxes11.getD 25 dflt11) = true := by decide +kernel
theorem box11_26 : checkBox 11 14 60 (boxes11.getD 26 dflt11) = true := by decide +kernel
theorem box11_27 : checkBox 11 14 60 (boxes11.getD 27 dflt11) = true := by decide +kernel
theorem box11_28 : checkBox 11 14 60 (boxes11.getD 28 dflt11) = true := by decide +kernel
theorem box11_29 : checkBox 11 14 60 (boxes11.getD 29 dflt11) = true := by decide +kernel
theorem box11_30 : checkBox 11 14 60 (boxes11.getD 30 dflt11) = true := by decide +kernel
theorem box11_31 : checkBox 11 14 60 (boxes11.getD 31 dflt11) = true := by decide +kernel
theorem box11_32 : checkBox 11 14 60 (boxes11.getD 32 dflt11) = true := by decide +kernel
theorem box11_33 : checkBox 11 14 60 (boxes11.getD 33 dflt11) = true := by decide +kernel
theorem box11_34 : checkBox 11 14 60 (boxes11.getD 34 dflt11) = true := by decide +kernel
theorem box11_35 : checkBox 11 14 60 (boxes11.getD 35 dflt11) = true := by decide +kernel
theorem box11_36 : checkBox 11 14 60 (boxes11.getD 36 dflt11) = true := by decide +kernel
theorem box11_37 : checkBox 11 14 60 (boxes11.getD 37 dflt11) = true := by decide +kernel
theorem box11_38 : checkBox 11 14 60 (boxes11.getD 38 dflt11) = true := by decide +kernel
theorem box11_39 : checkBox 11 14 60 (boxes11.getD 39 dflt11) = true := by decide +kernel
theorem box11_40 : checkBox 11 14 60 (boxes11.getD 40 dflt11) = true := by decide +kernel
theorem box11_41 : checkBox 11 14 60 (boxes11.getD 41 dflt11) = true := by decide +kernel
theorem box11_42 : checkBox 11 14 60 (boxes11.getD 42 dflt11) = true := by decide +kernel
theorem box11_43 : checkBox 11 14 60 (boxes11.getD 43 dflt11) = true := by decide +kernel
theorem box11_44 : checkBox 11 14 60 (boxes11.getD 44 dflt11) = true := by decide +kernel
theorem box11_45 : checkBox 11 14 60 (boxes11.getD 45 dflt11) = true := by decide +kernel
theorem box11_46 : checkBox 11 14 60 (boxes11.getD 46 dflt11) = true := by decide +kernel
theorem box11_47 : checkBox 11 14 60 (boxes11.getD 47 dflt11) = true := by decide +kernel
theorem box11_48 : checkBox 11 14 60 (boxes11.getD 48 dflt11) = true := by decide +kernel
theorem box11_49 : checkBox 11 14 60 (boxes11.getD 49 dflt11) = true := by decide +kernel
theorem box11_50 : checkBox 11 14 60 (boxes11.getD 50 dflt11) = true := by decide +kernel
theorem box11_51 : checkBox 11 14 60 (boxes11.getD 51 dflt11) = true := by decide +kernel
theorem box11_52 : checkBox 11 14 60 (boxes11.getD 52 dflt11) = true := by decide +kernel
theorem box11_53 : checkBox 11 14 60 (boxes11.getD 53 dflt11) = true := by decide +kernel
theorem box11_54 : checkBox 11 14 60 (boxes11.getD 54 dflt11) = true := by decide +kernel
theorem box11_55 : checkBox 11 14 60 (boxes11.getD 55 dflt11) = true := by decide +kernel
theorem box11_56 : checkBox 11 14 60 (boxes11.getD 56 dflt11) = true := by decide +kernel
theorem box11_57 : checkBox 11 14 60 (boxes11.getD 57 dflt11) = true := by decide +kernel
theorem box11_58 : checkBox 11 14 60 (boxes11.getD 58 dflt11) = true := by decide +kernel
theorem box11_59 : checkBox 11 14 60 (boxes11.getD 59 dflt11) = true := by decide +kernel
theorem box11_60 : checkBox 11 14 60 (boxes11.getD 60 dflt11) = true := by decide +kernel
theorem box11_61 : checkBox 11 14 60 (boxes11.getD 61 dflt11) = true := by decide +kernel
theorem box11_62 : checkBox 11 14 60 (boxes11.getD 62 dflt11) = true := by decide +kernel
theorem box11_63 : checkBox 11 14 60 (boxes11.getD 63 dflt11) = true := by decide +kernel
theorem box11_64 : checkBox 11 14 60 (boxes11.getD 64 dflt11) = true := by decide +kernel
theorem box11_65 : checkBox 11 14 60 (boxes11.getD 65 dflt11) = true := by decide +kernel
theorem box11_66 : checkBox 11 14 60 (boxes11.getD 66 dflt11) = true := by decide +kernel
theorem box11_67 : checkBox 11 14 60 (boxes11.getD 67 dflt11) = true := by decide +kernel
theorem box11_68 : checkBox 11 14 60 (boxes11.getD 68 dflt11) = true := by decide +kernel
theorem box11_69 : checkBox 11 14 60 (boxes11.getD 69 dflt11) = true := by decide +kernel
theorem box11_70 : checkBox 11 14 60 (boxes11.getD 70 dflt11) = true := by decide +kernel
theorem box11_71 : checkBox 11 14 60 (boxes11.getD 71 dflt11) = true := by decide +kernel
theorem box11_72 : checkBox 11 14 60 (boxes11.getD 72 dflt11) = true := by decide +kernel
theorem box11_73 : checkBox 11 14 60 (boxes11.getD 73 dflt11) = true := by decide +kernel
theorem box11_74 : checkBox 11 14 60 (boxes11.getD 74 dflt11) = true := by decide +kernel
theorem box11_75 : checkBox 11 14 60 (boxes11.getD 75 dflt11) = true := by decide +kernel
theorem box11_76 : checkBox 11 14 60 (boxes11.getD 76 dflt11) = true := by decide +kernel
theorem box11_77 : checkBox 11 14 60 (boxes11.getD 77 dflt11) = true := by decide +kernel
theorem box11_78 : checkBox 11 14 60 (boxes11.getD 78 dflt11) = true := by decide +kernel
theorem box11_79 : checkBox 11 14 60 (boxes11.getD 79 dflt11) = true := by decide +kernel
theorem box11_80 : checkBox 11 14 60 (boxes11.getD 80 dflt11) = true := by decide +kernel
theorem box11_81 : checkBox 11 14 60 (boxes11.getD 81 dflt11) = true := by decide +kernel
theorem box11_82 : checkBox 11 14 60 (boxes11.getD 82 dflt11) = true := by decide +kernel
theorem box11_83 : checkBox 11 14 60 (boxes11.getD 83 dflt11) = true := by decide +kernel
theorem box11_84 : checkBox 11 14 60 (boxes11.getD 84 dflt11) = true := by decide +kernel
theorem box11_85 : checkBox 11 14 60 (boxes11.getD 85 dflt11) = true := by decide +kernel
theorem box11_86 : checkBox 11 14 60 (boxes11.getD 86 dflt11) = true := by decide +kernel
theorem box11_87 : checkBox 11 14 60 (boxes11.getD 87 dflt11) = true := by decide +kernel
theorem box11_88 : checkBox 11 14 60 (boxes11.getD 88 dflt11) = true := by decide +kernel
theorem box11_89 : checkBox 11 14 60 (boxes11.getD 89 dflt11) = true := by decide +kernel
theorem box11_90 : checkBox 11 14 60 (boxes11.getD 90 dflt11) = true := by decide +kernel
theorem box11_91 : checkBox 11 14 60 (boxes11.getD 91 dflt11) = true := by decide +kernel
theorem box11_92 : checkBox 11 14 60 (boxes11.getD 92 dflt11) = true := by decide +kernel
theorem box11_93 : checkBox 11 14 60 (boxes11.getD 93 dflt11) = true := by decide +kernel
theorem box11_94 : checkBox 11 14 60 (boxes11.getD 94 dflt11) = true := by decide +kernel
theorem box11_95 : checkBox 11 14 60 (boxes11.getD 95 dflt11) = true := by decide +kernel
theorem box11_96 : checkBox 11 14 60 (boxes11.getD 96 dflt11) = true := by decide +kernel
theorem box11_97 : checkBox 11 14 60 (boxes11.getD 97 dflt11) = true := by decide +kernel
theorem box11_98 : checkBox 11 14 60 (boxes11.getD 98 dflt11) = true := by decide +kernel
theorem box11_99 : checkBox 11 14 60 (boxes11.getD 99 dflt11) = true := by decide +kernel
theorem box11_100 : checkBox 11 14 60 (boxes11.getD 100 dflt11) = true := by decide +kernel
theorem box11_101 : checkBox 11 14 60 (boxes11.getD 101 dflt11) = true := by decide +kernel
theorem box11_102 : checkBox 11 14 60 (boxes11.getD 102 dflt11) = true := by decide +kernel
theorem box11_103 : checkBox 11 14 60 (boxes11.getD 103 dflt11) = true := by decide +kernel
theorem box11_104 : checkBox 11 14 60 (boxes11.getD 104 dflt11) = true := by decide +kernel
theorem box11_105 : checkBox 11 14 60 (boxes11.getD 105 dflt11) = true := by decide +kernel
theorem box11_106 : checkBox 11 14 60 (boxes11.getD 106 dflt11) = true := by decide +kernel
theorem box11_107 : checkBox 11 14 60 (boxes11.getD 107 dflt11) = true := by decide +kernel
theorem box11_108 : checkBox 11 14 60 (boxes11.getD 108 dflt11) = true := by decide +kernel
theorem box11_109 : checkBox 11 14 60 (boxes11.getD 109 dflt11) = true := by decide +kernel
theorem box11_110 : checkBox 11 14 60 (boxes11.getD 110 dflt11) = true := by decide +kernel
theorem box11_111 : checkBox 11 14 60 (boxes11.getD 111 dflt11) = true := by decide +kernel
theorem box11_112 : checkBox 11 14 60 (boxes11.getD 112 dflt11) = true := by decide +kernel
theorem box11_113 : checkBox 11 14 60 (boxes11.getD 113 dflt11) = true := by decide +kernel
theorem box11_114 : checkBox 11 14 60 (boxes11.getD 114 dflt11) = true := by decide +kernel
theorem box11_115 : checkBox 11 14 60 (boxes11.getD 115 dflt11) = true := by decide +kernel
theorem box11_116 : checkBox 11 14 60 (boxes11.getD 116 dflt11) = true := by decide +kernel
theorem box11_117 : checkBox 11 14 60 (boxes11.getD 117 dflt11) = true := by decide +kernel
theorem box11_118 : checkBox 11 14 60 (boxes11.getD 118 dflt11) = true := by decide +kernel
theorem box11_119 : checkBox 11 14 60 (boxes11.getD 119 dflt11) = true := by decide +kernel
theorem box11_120 : checkBox 11 14 60 (boxes11.getD 120 dflt11) = true := by decide +kernel
theorem box11_121 : checkBox 11 14 60 (boxes11.getD 121 dflt11) = true := by decide +kernel
theorem box11_122 : checkBox 11 14 60 (boxes11.getD 122 dflt11) = true := by decide +kernel
theorem box11_123 : checkBox 11 14 60 (boxes11.getD 123 dflt11) = true := by decide +kernel
theorem box11_124 : checkBox 11 14 60 (boxes11.getD 124 dflt11) = true := by decide +kernel
theorem box11_125 : checkBox 11 14 60 (boxes11.getD 125 dflt11) = true := by decide +kernel
theorem box11_126 : checkBox 11 14 60 (boxes11.getD 126 dflt11) = true := by decide +kernel
theorem box11_127 : checkBox 11 14 60 (boxes11.getD 127 dflt11) = true := by decide +kernel
theorem box11_128 : checkBox 11 14 60 (boxes11.getD 128 dflt11) = true := by decide +kernel
theorem box11_129 : checkBox 11 14 60 (boxes11.getD 129 dflt11) = true := by decide +kernel
theorem box11_130 : checkBox 11 14 60 (boxes11.getD 130 dflt11) = true := by decide +kernel
theorem box11_131 : checkBox 11 14 60 (boxes11.getD 131 dflt11) = true := by decide +kernel
theorem box11_132 : checkBox 11 14 60 (boxes11.getD 132 dflt11) = true := by decide +kernel
theorem box11_133 : checkBox 11 14 60 (boxes11.getD 133 dflt11) = true := by decide +kernel
theorem box11_134 : checkBox 11 14 60 (boxes11.getD 134 dflt11) = true := by decide +kernel
theorem box11_135 : checkBox 11 14 60 (boxes11.getD 135 dflt11) = true := by decide +kernel
theorem box11_136 : checkBox 11 14 60 (boxes11.getD 136 dflt11) = true := by decide +kernel
theorem box11_137 : checkBox 11 14 60 (boxes11.getD 137 dflt11) = true := by decide +kernel
theorem box11_138 : checkBox 11 14 60 (boxes11.getD 138 dflt11) = true := by decide +kernel
theorem box11_139 : checkBox 11 14 60 (boxes11.getD 139 dflt11) = true := by decide +kernel
theorem box11_140 : checkBox 11 14 60 (boxes11.getD 140 dflt11) = true := by decide +kernel
theorem box11_141 : checkBox 11 14 60 (boxes11.getD 141 dflt11) = true := by decide +kernel
theorem box11_142 : checkBox 11 14 60 (boxes11.getD 142 dflt11) = true := by decide +kernel
theorem box11_143 : checkBox 11 14 60 (boxes11.getD 143 dflt11) = true := by decide +kernel
theorem box11_144 : checkBox 11 14 60 (boxes11.getD 144 dflt11) = true := by decide +kernel
theorem box11_145 : checkBox 11 14 60 (boxes11.getD 145 dflt11) = true := by decide +kernel
theorem box11_146 : checkBox 11 14 60 (boxes11.getD 146 dflt11) = true := by decide +kernel
theorem box11_147 : checkBox 11 14 60 (boxes11.getD 147 dflt11) = true := by decide +kernel
theorem box11_148 : checkBox 11 14 60 (boxes11.getD 148 dflt11) = true := by decide +kernel
theorem box11_149 : checkBox 11 14 60 (boxes11.getD 149 dflt11) = true := by decide +kernel
theorem box11_150 : checkBox 11 14 60 (boxes11.getD 150 dflt11) = true := by decide +kernel
theorem box11_151 : checkBox 11 14 60 (boxes11.getD 151 dflt11) = true := by decide +kernel
theorem box11_152 : checkBox 11 14 60 (boxes11.getD 152 dflt11) = true := by decide +kernel
theorem box11_153 : checkBox 11 14 60 (boxes11.getD 153 dflt11) = true := by decide +kernel
theorem box11_154 : checkBox 11 14 60 (boxes11.getD 154 dflt11) = true := by decide +kernel
theorem box11_155 : checkBox 11 14 60 (boxes11.getD 155 dflt11) = true := by decide +kernel
theorem box11_156 : checkBox 11 14 60 (boxes11.getD 156 dflt11) = true := by decide +kernel
theorem box11_157 : checkBox 11 14 60 (boxes11.getD 157 dflt11) = true := by decide +kernel
theorem box11_158 : checkBox 11 14 60 (boxes11.getD 158 dflt11) = true := by decide +kernel
theorem box11_159 : checkBox 11 14 60 (boxes11.getD 159 dflt11) = true := by decide +kernel
theorem box11_160 : checkBox 11 14 60 (boxes11.getD 160 dflt11) = true := by decide +kernel
theorem box11_161 : checkBox 11 14 60 (boxes11.getD 161 dflt11) = true := by decide +kernel
theorem box11_162 : checkBox 11 14 60 (boxes11.getD 162 dflt11) = true := by decide +kernel
theorem box11_163 : checkBox 11 14 60 (boxes11.getD 163 dflt11) = true := by decide +kernel
theorem box11_164 : checkBox 11 14 60 (boxes11.getD 164 dflt11) = true := by decide +kernel
theorem box11_165 : checkBox 11 14 60 (boxes11.getD 165 dflt11) = true := by decide +kernel
theorem box11_166 : checkBox 11 14 60 (boxes11.getD 166 dflt11) = true := by decide +kernel
theorem box11_167 : checkBox 11 14 60 (boxes11.getD 167 dflt11) = true := by decide +kernel

theorem boxes11_len : boxes11.length = 168 := by decide +kernel

theorem boxes11_ok : boxes11.all (checkBox 11 14 60) = true := by
  refine all_of_getD11 _ _ dflt11 ?_
  intro i hi
  rw [boxes11_len] at hi
  match i, hi with
  | 0, _ => exact box11_0
  | 1, _ => exact box11_1
  | 2, _ => exact box11_2
  | 3, _ => exact box11_3
  | 4, _ => exact box11_4
  | 5, _ => exact box11_5
  | 6, _ => exact box11_6
  | 7, _ => exact box11_7
  | 8, _ => exact box11_8
  | 9, _ => exact box11_9
  | 10, _ => exact box11_10
  | 11, _ => exact box11_11
  | 12, _ => exact box11_12
  | 13, _ => exact box11_13
  | 14, _ => exact box11_14
  | 15, _ => exact box11_15
  | 16, _ => exact box11_16
  | 17, _ => exact box11_17
  | 18, _ => exact box11_18
  | 19, _ => exact box11_19
  | 20, _ => exact box11_20
  | 21, _ => exact box11_21
  | 22, _ => exact box11_22
  | 23, _ => exact box11_23
  | 24, _ => exact box11_24
  | 25, _ => exact box11_25
  | 26, _ => exact box11_26
  | 27, _ => exact box11_27
  | 28, _ => exact box11_28
  | 29, _ => exact box11_29
  | 30, _ => exact box11_30
  | 31, _ => exact box11_31
  | 32, _ => exact box11_32
  | 33, _ => exact box11_33
  | 34, _ => exact box11_34
  | 35, _ => exact box11_35
  | 36, _ => exact box11_36
  | 37, _ => exact box11_37
  | 38, _ => exact box11_38
  | 39, _ => exact box11_39
  | 40, _ => exact box11_40
  | 41, _ => exact box11_41
  | 42, _ => exact box11_42
  | 43, _ => exact box11_43
  | 44, _ => exact box11_44
  | 45, _ => exact box11_45
  | 46, _ => exact box11_46
  | 47, _ => exact box11_47
  | 48, _ => exact box11_48
  | 49, _ => exact box11_49
  | 50, _ => exact box11_50
  | 51, _ => exact box11_51
  | 52, _ => exact box11_52
  | 53, _ => exact box11_53
  | 54, _ => exact box11_54
  | 55, _ => exact box11_55
  | 56, _ => exact box11_56
  | 57, _ => exact box11_57
  | 58, _ => exact box11_58
  | 59, _ => exact box11_59
  | 60, _ => exact box11_60
  | 61, _ => exact box11_61
  | 62, _ => exact box11_62
  | 63, _ => exact box11_63
  | 64, _ => exact box11_64
  | 65, _ => exact box11_65
  | 66, _ => exact box11_66
  | 67, _ => exact box11_67
  | 68, _ => exact box11_68
  | 69, _ => exact box11_69
  | 70, _ => exact box11_70
  | 71, _ => exact box11_71
  | 72, _ => exact box11_72
  | 73, _ => exact box11_73
  | 74, _ => exact box11_74
  | 75, _ => exact box11_75
  | 76, _ => exact box11_76
  | 77, _ => exact box11_77
  | 78, _ => exact box11_78
  | 79, _ => exact box11_79
  | 80, _ => exact box11_80
  | 81, _ => exact box11_81
  | 82, _ => exact box11_82
  | 83, _ => exact box11_83
  | 84, _ => exact box11_84
  | 85, _ => exact box11_85
  | 86, _ => exact box11_86
  | 87, _ => exact box11_87
  | 88, _ => exact box11_88
  | 89, _ => exact box11_89
  | 90, _ => exact box11_90
  | 91, _ => exact box11_91
  | 92, _ => exact box11_92
  | 93, _ => exact box11_93
  | 94, _ => exact box11_94
  | 95, _ => exact box11_95
  | 96, _ => exact box11_96
  | 97, _ => exact box11_97
  | 98, _ => exact box11_98
  | 99, _ => exact box11_99
  | 100, _ => exact box11_100
  | 101, _ => exact box11_101
  | 102, _ => exact box11_102
  | 103, _ => exact box11_103
  | 104, _ => exact box11_104
  | 105, _ => exact box11_105
  | 106, _ => exact box11_106
  | 107, _ => exact box11_107
  | 108, _ => exact box11_108
  | 109, _ => exact box11_109
  | 110, _ => exact box11_110
  | 111, _ => exact box11_111
  | 112, _ => exact box11_112
  | 113, _ => exact box11_113
  | 114, _ => exact box11_114
  | 115, _ => exact box11_115
  | 116, _ => exact box11_116
  | 117, _ => exact box11_117
  | 118, _ => exact box11_118
  | 119, _ => exact box11_119
  | 120, _ => exact box11_120
  | 121, _ => exact box11_121
  | 122, _ => exact box11_122
  | 123, _ => exact box11_123
  | 124, _ => exact box11_124
  | 125, _ => exact box11_125
  | 126, _ => exact box11_126
  | 127, _ => exact box11_127
  | 128, _ => exact box11_128
  | 129, _ => exact box11_129
  | 130, _ => exact box11_130
  | 131, _ => exact box11_131
  | 132, _ => exact box11_132
  | 133, _ => exact box11_133
  | 134, _ => exact box11_134
  | 135, _ => exact box11_135
  | 136, _ => exact box11_136
  | 137, _ => exact box11_137
  | 138, _ => exact box11_138
  | 139, _ => exact box11_139
  | 140, _ => exact box11_140
  | 141, _ => exact box11_141
  | 142, _ => exact box11_142
  | 143, _ => exact box11_143
  | 144, _ => exact box11_144
  | 145, _ => exact box11_145
  | 146, _ => exact box11_146
  | 147, _ => exact box11_147
  | 148, _ => exact box11_148
  | 149, _ => exact box11_149
  | 150, _ => exact box11_150
  | 151, _ => exact box11_151
  | 152, _ => exact box11_152
  | 153, _ => exact box11_153
  | 154, _ => exact box11_154
  | 155, _ => exact box11_155
  | 156, _ => exact box11_156
  | 157, _ => exact box11_157
  | 158, _ => exact box11_158
  | 159, _ => exact box11_159
  | 160, _ => exact box11_160
  | 161, _ => exact box11_161
  | 162, _ => exact box11_162
  | 163, _ => exact box11_163
  | 164, _ => exact box11_164
  | 165, _ => exact box11_165
  | 166, _ => exact box11_166
  | 167, _ => exact box11_167
  | n + 168, h => exact absurd h (by omega)

theorem cover11_ok : coverOK boxes11 tmax11 = true := by decide +kernel

end JensenThreshold.TailHP
