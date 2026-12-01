import Pruning.PairRun

namespace Pruning.Witness

/-- A gate is listed as (low output, high output), with zero-based wire numbers. -/
private def g (low high : Fin 93) (h : low ≠ high := by decide) : Gate 93 :=
  ⟨low, high, h⟩

def red : Network 93 :=
  [g 1 2, g 3 4, g 2 4, g 5 6, g 7 8, g 6 8,
   g 9 10, g 11 12, g 10 12, g 8 12, g 6 0, g 0 4,
   g 4 12, g 13 14, g 15 16, g 14 16, g 17 18, g 19 20,
   g 18 20, g 16 20, g 21 22, g 23 24, g 22 24, g 25 26,
   g 27 28, g 26 28, g 24 28, g 20 28, g 12 28, g 29 30,
   g 31 32, g 30 32, g 33 34, g 35 36, g 34 36, g 32 36,
   g 37 38, g 39 40, g 38 40, g 41 42, g 43 44, g 42 44,
   g 40 44, g 36 44, g 45 46, g 47 48, g 46 48, g 49 50,
   g 51 52, g 50 52, g 48 52, g 53 54, g 55 56, g 54 56,
   g 57 58, g 59 60, g 58 60, g 56 60, g 52 60, g 44 60,
   g 28 60, g 61 62, g 63 64, g 62 64, g 65 66, g 67 68,
   g 66 68, g 64 68, g 69 70, g 71 72, g 70 72, g 73 74,
   g 75 76, g 74 76, g 72 76, g 68 76, g 77 78, g 79 80,
   g 78 80, g 81 82, g 83 84, g 82 84, g 80 84, g 85 86,
   g 87 88, g 86 88, g 89 90, g 91 92, g 90 92, g 88 92,
   g 84 92, g 76 92, g 60 92]

def blue : Network 93 :=
  [g 61 63, g 65 67, g 69 71, g 73 75, g 77 79, g 81 83,
   g 85 87, g 89 91, g 1 3, g 5 7, g 9 11, g 13 15,
   g 17 19, g 21 23, g 25 27, g 29 31, g 33 35, g 37 39,
   g 41 43, g 45 47, g 49 51, g 53 55, g 57 59, g 62 63,
   g 66 67, g 70 71, g 74 75, g 78 79, g 82 83, g 86 87,
   g 90 91, g 0 2, g 3 7, g 10 11, g 14 15, g 18 19,
   g 22 23, g 26 27, g 30 31, g 34 35, g 38 39, g 42 43,
   g 46 47, g 50 51, g 54 55, g 58 59, g 63 64, g 67 71,
   g 72 75, g 79 80, g 83 87, g 88 91, g 2 7, g 8 11,
   g 15 16, g 19 23, g 24 27, g 31 32, g 35 39, g 40 43,
   g 47 48, g 51 55, g 56 59, g 64 68, g 71 75, g 80 84,
   g 87 91, g 4 7, g 11 16, g 20 23, g 27 32, g 36 39,
   g 43 48, g 52 55, g 59 68, g 75 76, g 84 91, g 7 12,
   g 16 23, g 32 39, g 44 48, g 55 68, g 76 91, g 12 23,
   g 28 39, g 48 60, g 68 91, g 23 39, g 60 91, g 39 91]

def selector : Network 93 := red ++ blue

end Pruning.Witness
