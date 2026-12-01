import Pruning.PairCheck

namespace Pruning.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem row31 : ∀ y : Fin 93, (31 : Fin 93) ≠ y → CorrectPair 31 y := by decide +kernel
private theorem row32 : ∀ y : Fin 93, (32 : Fin 93) ≠ y → CorrectPair 32 y := by decide +kernel
private theorem row33 : ∀ y : Fin 93, (33 : Fin 93) ≠ y → CorrectPair 33 y := by decide +kernel
private theorem row34 : ∀ y : Fin 93, (34 : Fin 93) ≠ y → CorrectPair 34 y := by decide +kernel
private theorem row35 : ∀ y : Fin 93, (35 : Fin 93) ≠ y → CorrectPair 35 y := by decide +kernel
private theorem row36 : ∀ y : Fin 93, (36 : Fin 93) ≠ y → CorrectPair 36 y := by decide +kernel
private theorem row37 : ∀ y : Fin 93, (37 : Fin 93) ≠ y → CorrectPair 37 y := by decide +kernel
private theorem row38 : ∀ y : Fin 93, (38 : Fin 93) ≠ y → CorrectPair 38 y := by decide +kernel
private theorem row39 : ∀ y : Fin 93, (39 : Fin 93) ≠ y → CorrectPair 39 y := by decide +kernel
private theorem row40 : ∀ y : Fin 93, (40 : Fin 93) ≠ y → CorrectPair 40 y := by decide +kernel
private theorem row41 : ∀ y : Fin 93, (41 : Fin 93) ≠ y → CorrectPair 41 y := by decide +kernel
private theorem row42 : ∀ y : Fin 93, (42 : Fin 93) ≠ y → CorrectPair 42 y := by decide +kernel
private theorem row43 : ∀ y : Fin 93, (43 : Fin 93) ≠ y → CorrectPair 43 y := by decide +kernel
private theorem row44 : ∀ y : Fin 93, (44 : Fin 93) ≠ y → CorrectPair 44 y := by decide +kernel
private theorem row45 : ∀ y : Fin 93, (45 : Fin 93) ≠ y → CorrectPair 45 y := by decide +kernel
private theorem row46 : ∀ y : Fin 93, (46 : Fin 93) ≠ y → CorrectPair 46 y := by decide +kernel
private theorem row47 : ∀ y : Fin 93, (47 : Fin 93) ≠ y → CorrectPair 47 y := by decide +kernel
private theorem row48 : ∀ y : Fin 93, (48 : Fin 93) ≠ y → CorrectPair 48 y := by decide +kernel
private theorem row49 : ∀ y : Fin 93, (49 : Fin 93) ≠ y → CorrectPair 49 y := by decide +kernel
private theorem row50 : ∀ y : Fin 93, (50 : Fin 93) ≠ y → CorrectPair 50 y := by decide +kernel
private theorem row51 : ∀ y : Fin 93, (51 : Fin 93) ≠ y → CorrectPair 51 y := by decide +kernel
private theorem row52 : ∀ y : Fin 93, (52 : Fin 93) ≠ y → CorrectPair 52 y := by decide +kernel
private theorem row53 : ∀ y : Fin 93, (53 : Fin 93) ≠ y → CorrectPair 53 y := by decide +kernel
private theorem row54 : ∀ y : Fin 93, (54 : Fin 93) ≠ y → CorrectPair 54 y := by decide +kernel
private theorem row55 : ∀ y : Fin 93, (55 : Fin 93) ≠ y → CorrectPair 55 y := by decide +kernel
private theorem row56 : ∀ y : Fin 93, (56 : Fin 93) ≠ y → CorrectPair 56 y := by decide +kernel
private theorem row57 : ∀ y : Fin 93, (57 : Fin 93) ≠ y → CorrectPair 57 y := by decide +kernel
private theorem row58 : ∀ y : Fin 93, (58 : Fin 93) ≠ y → CorrectPair 58 y := by decide +kernel
private theorem row59 : ∀ y : Fin 93, (59 : Fin 93) ≠ y → CorrectPair 59 y := by decide +kernel
private theorem row60 : ∀ y : Fin 93, (60 : Fin 93) ≠ y → CorrectPair 60 y := by decide +kernel
private theorem row61 : ∀ y : Fin 93, (61 : Fin 93) ≠ y → CorrectPair 61 y := by decide +kernel

/-- Kernel-checked rows for maximum inputs 31 through 61. -/
theorem batch1 : ∀ u : Fin 31, ∀ y : Fin 93,
    (⟨u.val + 31, by omega⟩ : Fin 93) ≠ y →
    CorrectPair ⟨u.val + 31, by omega⟩ y
  | ⟨0, _⟩ => row31
  | ⟨1, _⟩ => row32
  | ⟨2, _⟩ => row33
  | ⟨3, _⟩ => row34
  | ⟨4, _⟩ => row35
  | ⟨5, _⟩ => row36
  | ⟨6, _⟩ => row37
  | ⟨7, _⟩ => row38
  | ⟨8, _⟩ => row39
  | ⟨9, _⟩ => row40
  | ⟨10, _⟩ => row41
  | ⟨11, _⟩ => row42
  | ⟨12, _⟩ => row43
  | ⟨13, _⟩ => row44
  | ⟨14, _⟩ => row45
  | ⟨15, _⟩ => row46
  | ⟨16, _⟩ => row47
  | ⟨17, _⟩ => row48
  | ⟨18, _⟩ => row49
  | ⟨19, _⟩ => row50
  | ⟨20, _⟩ => row51
  | ⟨21, _⟩ => row52
  | ⟨22, _⟩ => row53
  | ⟨23, _⟩ => row54
  | ⟨24, _⟩ => row55
  | ⟨25, _⟩ => row56
  | ⟨26, _⟩ => row57
  | ⟨27, _⟩ => row58
  | ⟨28, _⟩ => row59
  | ⟨29, _⟩ => row60
  | ⟨30, _⟩ => row61
  | ⟨j + 31, h⟩ => by omega

end Pruning.Witness
