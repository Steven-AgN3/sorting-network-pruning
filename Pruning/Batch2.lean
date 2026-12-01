import Pruning.PairCheck

namespace Pruning.Witness
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem row62 : ∀ y : Fin 93, (62 : Fin 93) ≠ y → CorrectPair 62 y := by decide +kernel
private theorem row63 : ∀ y : Fin 93, (63 : Fin 93) ≠ y → CorrectPair 63 y := by decide +kernel
private theorem row64 : ∀ y : Fin 93, (64 : Fin 93) ≠ y → CorrectPair 64 y := by decide +kernel
private theorem row65 : ∀ y : Fin 93, (65 : Fin 93) ≠ y → CorrectPair 65 y := by decide +kernel
private theorem row66 : ∀ y : Fin 93, (66 : Fin 93) ≠ y → CorrectPair 66 y := by decide +kernel
private theorem row67 : ∀ y : Fin 93, (67 : Fin 93) ≠ y → CorrectPair 67 y := by decide +kernel
private theorem row68 : ∀ y : Fin 93, (68 : Fin 93) ≠ y → CorrectPair 68 y := by decide +kernel
private theorem row69 : ∀ y : Fin 93, (69 : Fin 93) ≠ y → CorrectPair 69 y := by decide +kernel
private theorem row70 : ∀ y : Fin 93, (70 : Fin 93) ≠ y → CorrectPair 70 y := by decide +kernel
private theorem row71 : ∀ y : Fin 93, (71 : Fin 93) ≠ y → CorrectPair 71 y := by decide +kernel
private theorem row72 : ∀ y : Fin 93, (72 : Fin 93) ≠ y → CorrectPair 72 y := by decide +kernel
private theorem row73 : ∀ y : Fin 93, (73 : Fin 93) ≠ y → CorrectPair 73 y := by decide +kernel
private theorem row74 : ∀ y : Fin 93, (74 : Fin 93) ≠ y → CorrectPair 74 y := by decide +kernel
private theorem row75 : ∀ y : Fin 93, (75 : Fin 93) ≠ y → CorrectPair 75 y := by decide +kernel
private theorem row76 : ∀ y : Fin 93, (76 : Fin 93) ≠ y → CorrectPair 76 y := by decide +kernel
private theorem row77 : ∀ y : Fin 93, (77 : Fin 93) ≠ y → CorrectPair 77 y := by decide +kernel
private theorem row78 : ∀ y : Fin 93, (78 : Fin 93) ≠ y → CorrectPair 78 y := by decide +kernel
private theorem row79 : ∀ y : Fin 93, (79 : Fin 93) ≠ y → CorrectPair 79 y := by decide +kernel
private theorem row80 : ∀ y : Fin 93, (80 : Fin 93) ≠ y → CorrectPair 80 y := by decide +kernel
private theorem row81 : ∀ y : Fin 93, (81 : Fin 93) ≠ y → CorrectPair 81 y := by decide +kernel
private theorem row82 : ∀ y : Fin 93, (82 : Fin 93) ≠ y → CorrectPair 82 y := by decide +kernel
private theorem row83 : ∀ y : Fin 93, (83 : Fin 93) ≠ y → CorrectPair 83 y := by decide +kernel
private theorem row84 : ∀ y : Fin 93, (84 : Fin 93) ≠ y → CorrectPair 84 y := by decide +kernel
private theorem row85 : ∀ y : Fin 93, (85 : Fin 93) ≠ y → CorrectPair 85 y := by decide +kernel
private theorem row86 : ∀ y : Fin 93, (86 : Fin 93) ≠ y → CorrectPair 86 y := by decide +kernel
private theorem row87 : ∀ y : Fin 93, (87 : Fin 93) ≠ y → CorrectPair 87 y := by decide +kernel
private theorem row88 : ∀ y : Fin 93, (88 : Fin 93) ≠ y → CorrectPair 88 y := by decide +kernel
private theorem row89 : ∀ y : Fin 93, (89 : Fin 93) ≠ y → CorrectPair 89 y := by decide +kernel
private theorem row90 : ∀ y : Fin 93, (90 : Fin 93) ≠ y → CorrectPair 90 y := by decide +kernel
private theorem row91 : ∀ y : Fin 93, (91 : Fin 93) ≠ y → CorrectPair 91 y := by decide +kernel
private theorem row92 : ∀ y : Fin 93, (92 : Fin 93) ≠ y → CorrectPair 92 y := by decide +kernel

/-- Kernel-checked rows for maximum inputs 62 through 92. -/
theorem batch2 : ∀ u : Fin 31, ∀ y : Fin 93,
    (⟨u.val + 62, by omega⟩ : Fin 93) ≠ y →
    CorrectPair ⟨u.val + 62, by omega⟩ y
  | ⟨0, _⟩ => row62
  | ⟨1, _⟩ => row63
  | ⟨2, _⟩ => row64
  | ⟨3, _⟩ => row65
  | ⟨4, _⟩ => row66
  | ⟨5, _⟩ => row67
  | ⟨6, _⟩ => row68
  | ⟨7, _⟩ => row69
  | ⟨8, _⟩ => row70
  | ⟨9, _⟩ => row71
  | ⟨10, _⟩ => row72
  | ⟨11, _⟩ => row73
  | ⟨12, _⟩ => row74
  | ⟨13, _⟩ => row75
  | ⟨14, _⟩ => row76
  | ⟨15, _⟩ => row77
  | ⟨16, _⟩ => row78
  | ⟨17, _⟩ => row79
  | ⟨18, _⟩ => row80
  | ⟨19, _⟩ => row81
  | ⟨20, _⟩ => row82
  | ⟨21, _⟩ => row83
  | ⟨22, _⟩ => row84
  | ⟨23, _⟩ => row85
  | ⟨24, _⟩ => row86
  | ⟨25, _⟩ => row87
  | ⟨26, _⟩ => row88
  | ⟨27, _⟩ => row89
  | ⟨28, _⟩ => row90
  | ⟨29, _⟩ => row91
  | ⟨30, _⟩ => row92
  | ⟨j + 31, h⟩ => by omega

end Pruning.Witness
