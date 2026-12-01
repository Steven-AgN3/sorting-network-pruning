import Pruning.PairCheck

namespace Pruning.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem row0 : ∀ y : Fin 93, (0 : Fin 93) ≠ y → CorrectPair 0 y := by decide +kernel
private theorem row1 : ∀ y : Fin 93, (1 : Fin 93) ≠ y → CorrectPair 1 y := by decide +kernel
private theorem row2 : ∀ y : Fin 93, (2 : Fin 93) ≠ y → CorrectPair 2 y := by decide +kernel
private theorem row3 : ∀ y : Fin 93, (3 : Fin 93) ≠ y → CorrectPair 3 y := by decide +kernel
private theorem row4 : ∀ y : Fin 93, (4 : Fin 93) ≠ y → CorrectPair 4 y := by decide +kernel
private theorem row5 : ∀ y : Fin 93, (5 : Fin 93) ≠ y → CorrectPair 5 y := by decide +kernel
private theorem row6 : ∀ y : Fin 93, (6 : Fin 93) ≠ y → CorrectPair 6 y := by decide +kernel
private theorem row7 : ∀ y : Fin 93, (7 : Fin 93) ≠ y → CorrectPair 7 y := by decide +kernel
private theorem row8 : ∀ y : Fin 93, (8 : Fin 93) ≠ y → CorrectPair 8 y := by decide +kernel
private theorem row9 : ∀ y : Fin 93, (9 : Fin 93) ≠ y → CorrectPair 9 y := by decide +kernel
private theorem row10 : ∀ y : Fin 93, (10 : Fin 93) ≠ y → CorrectPair 10 y := by decide +kernel
private theorem row11 : ∀ y : Fin 93, (11 : Fin 93) ≠ y → CorrectPair 11 y := by decide +kernel
private theorem row12 : ∀ y : Fin 93, (12 : Fin 93) ≠ y → CorrectPair 12 y := by decide +kernel
private theorem row13 : ∀ y : Fin 93, (13 : Fin 93) ≠ y → CorrectPair 13 y := by decide +kernel
private theorem row14 : ∀ y : Fin 93, (14 : Fin 93) ≠ y → CorrectPair 14 y := by decide +kernel
private theorem row15 : ∀ y : Fin 93, (15 : Fin 93) ≠ y → CorrectPair 15 y := by decide +kernel
private theorem row16 : ∀ y : Fin 93, (16 : Fin 93) ≠ y → CorrectPair 16 y := by decide +kernel
private theorem row17 : ∀ y : Fin 93, (17 : Fin 93) ≠ y → CorrectPair 17 y := by decide +kernel
private theorem row18 : ∀ y : Fin 93, (18 : Fin 93) ≠ y → CorrectPair 18 y := by decide +kernel
private theorem row19 : ∀ y : Fin 93, (19 : Fin 93) ≠ y → CorrectPair 19 y := by decide +kernel
private theorem row20 : ∀ y : Fin 93, (20 : Fin 93) ≠ y → CorrectPair 20 y := by decide +kernel
private theorem row21 : ∀ y : Fin 93, (21 : Fin 93) ≠ y → CorrectPair 21 y := by decide +kernel
private theorem row22 : ∀ y : Fin 93, (22 : Fin 93) ≠ y → CorrectPair 22 y := by decide +kernel
private theorem row23 : ∀ y : Fin 93, (23 : Fin 93) ≠ y → CorrectPair 23 y := by decide +kernel
private theorem row24 : ∀ y : Fin 93, (24 : Fin 93) ≠ y → CorrectPair 24 y := by decide +kernel
private theorem row25 : ∀ y : Fin 93, (25 : Fin 93) ≠ y → CorrectPair 25 y := by decide +kernel
private theorem row26 : ∀ y : Fin 93, (26 : Fin 93) ≠ y → CorrectPair 26 y := by decide +kernel
private theorem row27 : ∀ y : Fin 93, (27 : Fin 93) ≠ y → CorrectPair 27 y := by decide +kernel
private theorem row28 : ∀ y : Fin 93, (28 : Fin 93) ≠ y → CorrectPair 28 y := by decide +kernel
private theorem row29 : ∀ y : Fin 93, (29 : Fin 93) ≠ y → CorrectPair 29 y := by decide +kernel
private theorem row30 : ∀ y : Fin 93, (30 : Fin 93) ≠ y → CorrectPair 30 y := by decide +kernel

/-- Kernel-checked rows for maximum inputs 0 through 30. -/
theorem batch0 : ∀ u : Fin 31, ∀ y : Fin 93,
    (⟨u.val + 0, by omega⟩ : Fin 93) ≠ y →
    CorrectPair ⟨u.val + 0, by omega⟩ y
  | ⟨0, _⟩ => row0
  | ⟨1, _⟩ => row1
  | ⟨2, _⟩ => row2
  | ⟨3, _⟩ => row3
  | ⟨4, _⟩ => row4
  | ⟨5, _⟩ => row5
  | ⟨6, _⟩ => row6
  | ⟨7, _⟩ => row7
  | ⟨8, _⟩ => row8
  | ⟨9, _⟩ => row9
  | ⟨10, _⟩ => row10
  | ⟨11, _⟩ => row11
  | ⟨12, _⟩ => row12
  | ⟨13, _⟩ => row13
  | ⟨14, _⟩ => row14
  | ⟨15, _⟩ => row15
  | ⟨16, _⟩ => row16
  | ⟨17, _⟩ => row17
  | ⟨18, _⟩ => row18
  | ⟨19, _⟩ => row19
  | ⟨20, _⟩ => row20
  | ⟨21, _⟩ => row21
  | ⟨22, _⟩ => row22
  | ⟨23, _⟩ => row23
  | ⟨24, _⟩ => row24
  | ⟨25, _⟩ => row25
  | ⟨26, _⟩ => row26
  | ⟨27, _⟩ => row27
  | ⟨28, _⟩ => row28
  | ⟨29, _⟩ => row29
  | ⟨30, _⟩ => row30
  | ⟨j + 31, h⟩ => by omega

end Pruning.Witness
