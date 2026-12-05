module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v1), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.Symmetries
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Algebra.TemperleyLieb.MarkovTrace

/-!
# Ferromagnetic Heisenberg Hamiltonians on Rings, Open Chains, and Graphs

This module formalizes the ferromagnetic Heisenberg bond interaction and Hamiltonians from
Sections 1–3 of Heson, Starr, and Thornton (`arXiv:2307.12773v1`) on
`QuantumInformation.QubitSpace L`, together with their Temperley–Lieb bridge to
`TauCeti.TemperleyLieb.spinGenerator`, positivity bounds, and $\mathrm{SU}(2)$ and lattice
symmetries.

## Main declarations

* `Papers.arxiv_2307_12773.heisenbergBond`: bond interaction
  $h^{\mathrm{FM}}_{\alpha,\beta} = -S^{(1)}_\alpha S^{(1)}_\beta - S^{(2)}_\alpha S^{(2)}_\beta
  - S^{(3)}_\alpha S^{(3)}_\beta + \frac{1}{4}\mathbbm{1}$.
* `Papers.arxiv_2307_12773.ringHamiltonian`: spin-ring Hamiltonian $H^{\mathrm{FM}}(T_L)$.
* `Papers.arxiv_2307_12773.openChainHamiltonian`: open-chain Hamiltonian $H^{\mathrm{FM}}(C_L)$.
* `Papers.arxiv_2307_12773.graphHamiltonian`: general graph Hamiltonian
  $H^{\mathrm{FM}}(\mathcal{G})$.
* `Papers.arxiv_2307_12773.xxzRingHamiltonian`: anisotropic XXZ spin-ring Hamiltonian
  $H^{(q)}_{[1,L]}$ (Section 3, Remark).
* `Papers.arxiv_2307_12773.heisenbergBond_eq_spinGenerator`: exact identification of
  $-2 h^{\mathrm{FM}}_{\alpha,\beta}$ with `TauCeti.TemperleyLieb.spinGenerator 1 α β`.

## Source correspondence

* Section 1 (`eq:HamDef`, lines 128–200): bond interaction, ladder form, and $\mathrm{SU}(2)$ /
  Casimir commutation of $H^{\mathrm{FM}}(T_L)$.
* Section 2 (lines 353–383): open-chain Hamiltonian $H^{\mathrm{FM}}(C_L)$ and general graph
  Hamiltonian $H^{\mathrm{FM}}(\mathcal{G})$.
* Section 3 (Remark, lines 837–849): XXZ spin-ring Hamiltonian $H^{(q)}_{[1,L]}$.

## Formalization Notes

None in this module.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

section Hamiltonians

variable {L : ℕ}

/-- The nearest-neighbor ferromagnetic Heisenberg bond interaction
$h^{\mathrm{FM}}_{\alpha,\beta} = -S^{(1)}_\alpha S^{(1)}_\beta - S^{(2)}_\alpha S^{(2)}_\beta -
S^{(3)}_\alpha S^{(3)}_\beta + \frac{1}{4}\mathbbm{1}$ (Equation `eq:HamDef`). -/
noncomputable def heisenbergBond (α β : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  -(spinX α ∘ₗ spinX β) - (spinY α ∘ₗ spinY β) - (spinZ α ∘ₗ spinZ β) +
    (1 / 4 : ℂ) • LinearMap.id

lemma heisenbergBond_def (α β : Fin L) :
    heisenbergBond α β = -(spinX α ∘ₗ spinX β) - (spinY α ∘ₗ spinY β) - (spinZ α ∘ₗ spinZ β) +
      (1 / 4 : ℂ) • LinearMap.id := by rfl

lemma heisenbergBond_comm (α β : Fin L) : heisenbergBond α β = heisenbergBond β α := by
  simp only [heisenbergBond_def, spinX_comm α β, spinY_comm α β, spinZ_comm α β]

/-- Equivalent ladder form of the Heisenberg bond interaction (Section 1, lines 181–185):
$h^{\mathrm{FM}}_{\alpha,\beta} = \frac{1}{4}\mathbbm{1} - S^{(3)}_\alpha S^{(3)}_\beta -
\frac{1}{2} S^+_\alpha S^-_\beta - \frac{1}{2} S^-_\alpha S^+_\beta$. -/
theorem heisenbergBond_eq_ladder (α β : Fin L) :
    heisenbergBond α β = (1 / 4 : ℂ) • LinearMap.id - spinZ α ∘ₗ spinZ β -
      (1 / 2 : ℂ) • (spinPlus α ∘ₗ spinMinus β) -
      (1 / 2 : ℂ) • (spinMinus α ∘ₗ spinPlus β) := by
  ext ψ x
  by_cases h : α = β
  · subst h
    simp only [heisenbergBond_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.add_apply,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, spinX_apply, spinY_apply,
      spinZ_apply, spinPlus_apply, spinMinus_apply, bitFlip_bitFlip, bitFlip_same]
    cases hx : x α <;> simp only [bitSpin_false, bitSpin_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg] <;>
      · ring_nf; rw [Complex.I_sq]; ring
  · simp only [heisenbergBond_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.add_apply,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, spinX_apply, spinY_apply,
      spinZ_apply, spinPlus_apply, spinMinus_apply, bitFlip_ne x (Ne.symm h)]
    cases hxa : x α <;> cases hxb : x β <;>
      simp only [bitSpin_false, bitSpin_true, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one,
        Complex.ofReal_neg] <;>
      · rw [bitFlip_comm α β x]; ring_nf; rw [Complex.I_sq]; ring

/-- Swap-projector representation of $h^{\mathrm{FM}}_{\alpha,\beta}$ for $\alpha \ne \beta$:
$h^{\mathrm{FM}}_{\alpha,\beta} = \frac{1}{2}(\mathbbm{1} - \mathrm{SWAP}_{\alpha,\beta})$. -/
theorem heisenbergBond_eq_half_sub_permOp {α β : Fin L} (h : α ≠ β) :
    heisenbergBond α β = (1 / 2 : ℂ) • (LinearMap.id - permOp (Equiv.swap α β)) := by
  ext ψ x
  have hswap : x α ≠ x β → bitFlip α (bitFlip β x) = x ∘ Equiv.swap α β := by
    intro hne
    funext γ
    by_cases hγα : γ = α
    · subst hγα
      simp only [bitFlip_same, bitFlip_ne x h, Function.comp_apply, Equiv.swap_apply_left]
      cases ha : x γ <;> cases hb : x β <;> simp_all
    · by_cases hγβ : γ = β
      · subst hγβ
        simp only [bitFlip_ne _ h.symm, bitFlip_same, Function.comp_apply, Equiv.swap_apply_right]
        cases ha : x α <;> cases hb : x γ <;> simp_all
      · simp [bitFlip_ne _ hγα, bitFlip_ne _ hγβ, Equiv.swap_apply_of_ne_of_ne hγα hγβ]
  have hsame : x α = x β → x ∘ Equiv.swap α β = x := by
    intro heq
    funext γ
    by_cases hγα : γ = α
    · subst hγα; simp [heq]
    · by_cases hγβ : γ = β
      · subst hγβ; simp [heq]
      · simp [Equiv.swap_apply_of_ne_of_ne hγα hγβ]
  rw [heisenbergBond_eq_ladder]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, spinZ_apply, spinPlus_apply, spinMinus_apply,
    permOp_apply, bitFlip_ne x h.symm]
  cases hxa : x α <;> cases hxb : x β
  · rw [hsame (by rw [hxa, hxb])]; simp; ring
  · have hs := hswap (by simp [hxa, hxb])
    rw [bitFlip_comm α β x, hs]
    simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_false, bitSpin_true, Complex.ofReal_one,
      Complex.ofReal_neg]
    ring
  · have hs := hswap (by simp [hxa, hxb])
    rw [bitFlip_comm α β x, hs]
    simp only [Bool.false_eq_true, ↓reduceIte, bitSpin_true, bitSpin_false, Complex.ofReal_one,
      Complex.ofReal_neg]
    ring
  · rw [hsame (by rw [hxa, hxb])]; simp; ring

/-- Coordinate formula for $h^{\mathrm{FM}}_{\alpha,\beta}$ on distinct sites $\alpha \ne \beta$. -/
lemma heisenbergBond_apply {α β : Fin L} (h : α ≠ β) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (heisenbergBond α β ψ).ofLp x =
      (1 / 2 : ℂ) * (ψ.ofLp x - ψ.ofLp (x ∘ Equiv.swap α β)) := by
  rw [heisenbergBond_eq_half_sub_permOp h]
  simp [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, permOp_apply]

/-- Action of $h^{\mathrm{FM}}_{\alpha,\beta}$ on a computational basis ket for
$\alpha \ne \beta$. -/
lemma heisenbergBond_ket {α β : Fin L} (h : α ≠ β) (x : Fin L → Bool) :
    heisenbergBond α β (ket x) =
      (1 / 2 : ℂ) • (ket x - ket (x ∘ Equiv.swap α β)) := by
  rw [heisenbergBond_eq_half_sub_permOp h, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, permOp_ket, Equiv.symm_swap]

/-- Bridge to TauCeti's Temperley–Lieb spin representation: for $\alpha \ne \beta$,
$-2 h^{\mathrm{FM}}_{\alpha,\beta}$ is the matrix `TauCeti.TemperleyLieb.spinGenerator 1 α β`. -/
theorem heisenbergBond_eq_spinGenerator {α β : Fin L} (h : α ≠ β) :
    heisenbergBond α β =
      (-(1 / 2 : ℂ)) • Matrix.toEuclideanLin
        (TauCeti.TemperleyLieb.spinGenerator (1 : ℂˣ) α β) := by
  classical
  ext ψ x
  rw [heisenbergBond_apply h]
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  have hsum : ∑ y : Fin L → Bool,
      TauCeti.TemperleyLieb.spinGenerator (1 : ℂˣ) α β x y * ψ.ofLp y =
      -(ψ.ofLp x - ψ.ofLp (x ∘ Equiv.swap α β)) := by
    by_cases hxy : x α = x β
    · have hsame : x ∘ Equiv.swap α β = x := by
        funext γ
        by_cases hγα : γ = α; · subst hγα; simp [hxy]
        by_cases hγβ : γ = β; · subst hγβ; simp [hxy]
        simp [Equiv.swap_apply_of_ne_of_ne hγα hγβ]
      rw [hsame, sub_self, neg_zero]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [TauCeti.TemperleyLieb.spinGenerator_apply]
      split_ifs
      · rw [hxy, TauCeti.TemperleyLieb.spinCup_self]; simp
      · simp
    · have hne : x ≠ x ∘ Equiv.swap α β := by
        intro hEq
        have := congrFun hEq α
        simp only [Function.comp_apply, Equiv.swap_apply_left] at this
        exact hxy this
      have hsupp : ∀ y : Fin L → Bool, y ∈ Finset.univ →
          y ≠ x → y ≠ x ∘ Equiv.swap α β →
          TauCeti.TemperleyLieb.spinGenerator (1 : ℂˣ) α β x y * ψ.ofLp y = 0 := by
        intro y _ hyx hys
        rw [TauCeti.TemperleyLieb.spinGenerator_apply]
        split_ifs with hrest
        · by_cases hyab : y α = y β
          · rw [hyab, TauCeti.TemperleyLieb.spinCap_self]; simp
          · exfalso
            cases hxa : x α <;> cases hxb : x β <;> cases hya : y α <;> cases hyb : y β
            · exact hxy (by rw [hxa, hxb])
            · exact hxy (by rw [hxa, hxb])
            · exact hxy (by rw [hxa, hxb])
            · exact hxy (by rw [hxa, hxb])
            · exact hyab (by rw [hya, hyb])
            · apply hyx; ext γ
              by_cases hγα : γ = α; · subst hγα; rw [hya, hxa]
              by_cases hγβ : γ = β; · subst hγβ; rw [hyb, hxb]
              exact (hrest γ (by simp [hγα, hγβ])).symm
            · apply hys; ext γ
              by_cases hγα : γ = α; · subst hγα; simp [hya, hxb]
              by_cases hγβ : γ = β; · subst hγβ; simp [hyb, hxa]
              simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hγα hγβ]
              exact (hrest γ (by simp [hγα, hγβ])).symm
            · exact hyab (by rw [hya, hyb])
            · exact hyab (by rw [hya, hyb])
            · apply hys; ext γ
              by_cases hγα : γ = α; · subst hγα; simp [hya, hxb]
              by_cases hγβ : γ = β; · subst hγβ; simp [hyb, hxa]
              simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hγα hγβ]
              exact (hrest γ (by simp [hγα, hγβ])).symm
            · apply hyx; ext γ
              by_cases hγα : γ = α; · subst hγα; rw [hya, hxa]
              by_cases hγβ : γ = β; · subst hγβ; rw [hyb, hxb]
              exact (hrest γ (by simp [hγα, hγβ])).symm
            · exact hyab (by rw [hya, hyb])
            · exact hxy (by rw [hxa, hxb])
            · exact hxy (by rw [hxa, hxb])
            · exact hxy (by rw [hxa, hxb])
            · exact hxy (by rw [hxa, hxb])
        · simp
      rw [Finset.sum_eq_add x (x ∘ Equiv.swap α β) hne (fun y hy ⟨hyx, hys⟩ ↦ hsupp y hy hyx hys)
        (fun hx ↦ absurd (Finset.mem_univ x) hx) (fun hs ↦ absurd (Finset.mem_univ _) hs)]
      have hrest_swap : ∀ l : Fin L, l ≠ α → l ≠ β → x l = x (Equiv.swap α β l) := fun l h1 h2 ↦ by
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [TauCeti.TemperleyLieb.spinGenerator_apply,
        Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      cases hxa : x α <;> cases hxb : x β
      · exact absurd (by rw [hxa, hxb]) hxy
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, implies_true, ↓reduceIte,
          TauCeti.TemperleyLieb.spinCup_false_true, TauCeti.TemperleyLieb.spinCap_false_true,
          inv_one, Units.val_one, mul_neg, mul_one, neg_mul, one_mul, and_imp,
          TauCeti.TemperleyLieb.spinCap_true_false, ite_mul, zero_mul, neg_sub]
        split_ifs with hc
        · ring
        · exact absurd hrest_swap hc
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, implies_true, ↓reduceIte,
          TauCeti.TemperleyLieb.spinCup_true_false, Units.val_one,
          TauCeti.TemperleyLieb.spinCap_true_false, mul_one, neg_mul, one_mul, and_imp,
          TauCeti.TemperleyLieb.spinCap_false_true, inv_one, mul_neg, neg_neg, ite_mul,
          zero_mul, neg_sub]
        split_ifs with hc
        · ring
        · exact absurd hrest_swap hc
      · exact absurd (by rw [hxa, hxb]) hxy
  rw [hsum]
  ring

lemma isSymmetric_heisenbergBond (α β : Fin L) : (heisenbergBond α β).IsSymmetric := by
  intro φ ψ
  simp only [heisenbergBond_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, inner_smul_left,
    inner_smul_right]
  have hx : ⟪spinX α (spinX β φ), ψ⟫_ℂ = ⟪φ, spinX α (spinX β ψ)⟫_ℂ := by
    rw [isSymmetric_spinX α, isSymmetric_spinX β, ← LinearMap.comp_apply, spinX_comm β α]
    rfl
  have hy : ⟪spinY α (spinY β φ), ψ⟫_ℂ = ⟪φ, spinY α (spinY β ψ)⟫_ℂ := by
    rw [isSymmetric_spinY α, isSymmetric_spinY β, ← LinearMap.comp_apply, spinY_comm β α]
    rfl
  have hz : ⟪spinZ α (spinZ β φ), ψ⟫_ℂ = ⟪φ, spinZ α (spinZ β ψ)⟫_ℂ := by
    rw [isSymmetric_spinZ α, isSymmetric_spinZ β, ← LinearMap.comp_apply, spinZ_comm β α]
    rfl
  have h14 : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [hx, hy, hz, h14]

lemma heisenbergBond_comp_self {α β : Fin L} (h : α ≠ β) :
    heisenbergBond α β ∘ₗ heisenbergBond α β = heisenbergBond α β := by
  rw [heisenbergBond_eq_half_sub_permOp h]
  have hsq : permOp (Equiv.swap α β) ∘ₗ permOp (Equiv.swap α β) = LinearMap.id := by
    rw [← permOp_mul, Equiv.swap_mul_self, permOp_one]
  ext ψ x
  have hsqx := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x) (LinearMap.congr_fun hsq ψ)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hsqx ⊢
  rw [hsqx]
  ring

private lemma re_inner_self_eq_norm_sq (v : QubitSpace L) :
    (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  have h : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

lemma re_inner_heisenbergBond_nonneg {α β : Fin L} (h : α ≠ β) (ψ : QubitSpace L) :
    0 ≤ (⟪ψ, heisenbergBond α β ψ⟫_ℂ).re := by
  have heq : ⟪ψ, heisenbergBond α β ψ⟫_ℂ =
      ⟪heisenbergBond α β ψ, heisenbergBond α β ψ⟫_ℂ := by
    conv_lhs => rw [← heisenbergBond_comp_self h]
    rw [LinearMap.comp_apply, isSymmetric_heisenbergBond α β]
  rw [heq, re_inner_self_eq_norm_sq]
  exact sq_nonneg _

lemma re_inner_heisenbergBond_le_norm_sq {α β : Fin L} (h : α ≠ β) (ψ : QubitSpace L) :
    (⟪ψ, heisenbergBond α β ψ⟫_ℂ).re ≤ ‖ψ‖ ^ 2 := by
  have hproj : ⟪ψ - heisenbergBond α β ψ, ψ - heisenbergBond α β ψ⟫_ℂ =
      ⟪ψ, ψ⟫_ℂ - ⟪ψ, heisenbergBond α β ψ⟫_ℂ := by
    have hsym := isSymmetric_heisenbergBond α β
    have hidem := LinearMap.congr_fun (heisenbergBond_comp_self h) ψ
    rw [LinearMap.comp_apply] at hidem
    rw [inner_sub_left, inner_sub_right, inner_sub_right, ← hsym (heisenbergBond α β ψ) ψ,
      hidem, hsym ψ ψ]
    ring
  have hnn : 0 ≤ (⟪ψ, ψ⟫_ℂ - ⟪ψ, heisenbergBond α β ψ⟫_ℂ).re := by
    rw [← hproj, re_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [Complex.sub_re, re_inner_self_eq_norm_sq] at hnn
  linarith

private lemma heisenbergBond_self_eq (α : Fin L) :
    heisenbergBond α α = -(1 / 2 : ℂ) • LinearMap.id := by
  ext φ y
  simp only [heisenbergBond_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, spinX_apply, spinY_apply,
    spinZ_apply, bitFlip_bitFlip, bitFlip_same]
  cases hy : y α <;> simp only [bitSpin_false, bitSpin_true, Bool.not_false, Bool.not_true,
    Complex.ofReal_one, Complex.ofReal_neg] <;>
    · ring_nf; rw [Complex.I_sq]; ring

/-- Each bond interaction commutes with $S^{(1)}_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinX_heisenbergBond (α β : Fin L) :
    commutatorOp (totalSpinX L) (heisenbergBond α β) = 0 := by
  by_cases h : α = β
  · subst h; rw [heisenbergBond_self_eq, commutatorOp_def]; ext ψ x; simp
  · rw [heisenbergBond_eq_half_sub_permOp h, commutatorOp_def]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← permOp_comp_totalSpinX, sub_self]

/-- Each bond interaction commutes with $S^{(2)}_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinY_heisenbergBond (α β : Fin L) :
    commutatorOp (totalSpinY L) (heisenbergBond α β) = 0 := by
  by_cases h : α = β
  · subst h; rw [heisenbergBond_self_eq, commutatorOp_def]; ext ψ x; simp
  · rw [heisenbergBond_eq_half_sub_permOp h, commutatorOp_def]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← permOp_comp_totalSpinY, sub_self]

/-- Each bond interaction commutes with $S^{(3)}_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinZ_heisenbergBond (α β : Fin L) :
    commutatorOp (totalSpinZ L) (heisenbergBond α β) = 0 := by
  by_cases h : α = β
  · subst h; rw [heisenbergBond_self_eq, commutatorOp_def]; ext ψ x; simp
  · rw [heisenbergBond_eq_half_sub_permOp h, commutatorOp_def]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← permOp_comp_totalSpinZ, sub_self]

/-- Each bond interaction commutes with $S^+_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinPlus_heisenbergBond (α β : Fin L) :
    commutatorOp (totalSpinPlus L) (heisenbergBond α β) = 0 := by
  by_cases h : α = β
  · subst h; rw [heisenbergBond_self_eq, commutatorOp_def]; ext ψ x; simp
  · rw [heisenbergBond_eq_half_sub_permOp h, commutatorOp_def]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← permOp_comp_totalSpinPlus, sub_self]

/-- Each bond interaction commutes with $S^-_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinMinus_heisenbergBond (α β : Fin L) :
    commutatorOp (totalSpinMinus L) (heisenbergBond α β) = 0 := by
  by_cases h : α = β
  · subst h; rw [heisenbergBond_self_eq, commutatorOp_def]; ext ψ x; simp
  · rw [heisenbergBond_eq_half_sub_permOp h, commutatorOp_def]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← permOp_comp_totalSpinMinus, sub_self]

/-- Each bond interaction commutes with the Casimir operator $\mathcal{C}_{\mathrm{tot}}$. -/
lemma commutatorOp_casimirOp_heisenbergBond (α β : Fin L) :
    commutatorOp (casimirOp L) (heisenbergBond α β) = 0 := by
  by_cases h : α = β
  · subst h; rw [heisenbergBond_self_eq, commutatorOp_def]; ext ψ x; simp
  · rw [heisenbergBond_eq_half_sub_permOp h, commutatorOp_def]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← permOp_comp_casimirOp, sub_self]

/-- Conjugation of a bond interaction by a site permutation. -/
lemma permOp_comp_heisenbergBond (σ : Equiv.Perm (Fin L)) (α β : Fin L) :
    permOp σ ∘ₗ heisenbergBond α β = heisenbergBond (σ α) (σ β) ∘ₗ permOp σ := by
  by_cases h : α = β
  · subst h
    rw [heisenbergBond_self_eq, heisenbergBond_self_eq]
    ext ψ x; simp
  · have hσ : σ α ≠ σ β := σ.injective.ne h
    rw [heisenbergBond_eq_half_sub_permOp hσ, heisenbergBond_eq_half_sub_permOp h]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← permOp_mul]
    congr 2
    have hsw : σ * Equiv.swap α β = Equiv.swap (σ α) (σ β) * σ := by
      ext i
      by_cases hiα : i = α
      · subst hiα; simp
      · by_cases hiβ : i = β
        · subst hiβ; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hiα hiβ,
            Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hiα) (σ.injective.ne hiβ)]
    rw [hsw]

/-- Global spin flip commutes with every bond interaction. -/
lemma spinFlipOp_comp_heisenbergBond (α β : Fin L) :
    spinFlipOp L ∘ₗ heisenbergBond α β = heisenbergBond α β ∘ₗ spinFlipOp L := by
  by_cases h : α = β
  · subst h; rw [heisenbergBond_self_eq]; ext ψ x; simp
  · rw [heisenbergBond_eq_half_sub_permOp h]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, spinFlipOp_comp_permOp]

/-- Ferromagnetic Heisenberg Hamiltonian on the spin ring $T_L$ (Equation `eq:HamDef`):
$H^{\mathrm{FM}}(T_L) = \sum_{\alpha=1}^L h^{\mathrm{FM}}_{\alpha, [\alpha+1]}$. -/
noncomputable def ringHamiltonian (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, heisenbergBond α (finRotate L α)

/-- Ferromagnetic Heisenberg Hamiltonian on the open chain $C_L$ (Section 2, line 358):
$H^{\mathrm{FM}}(C_L) = \sum_{\alpha=1}^{L-1} h^{\mathrm{FM}}_{\alpha, \alpha+1}$. -/
noncomputable def openChainHamiltonian (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin (L - 1), heisenbergBond ⟨α.1, by omega⟩ ⟨α.1 + 1, by omega⟩

/-- Ferromagnetic Heisenberg Hamiltonian on a finite simple graph $\mathcal{G}$ on `Fin L`
(Section 2, line 377):
$H^{\mathrm{FM}}(\mathcal{G}) = \sum_{\{\alpha,\beta\} \in \mathcal{E}}
h^{\mathrm{FM}}_{\alpha,\beta}$. -/
noncomputable def graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L)) [DecidableRel G.Adj] :
    QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun α β ↦ heisenbergBond α β, fun α β ↦ heisenbergBond_comm α β⟩ e

/-- Spin-$1/2$ XXZ spin-ring Hamiltonian with Ising-like anisotropy $q \in \mathbb{R}$
(Section 3, Remark, lines 839–842):
$H^{(q)}_{[1,L]} = \sum_{\alpha=1}^L \left(\frac{1}{4}\mathbbm{1} - S^{(3)}_\alpha
S^{(3)}_{[\alpha+1]} - \frac{2}{q + q^{-1}}(S^{(1)}_\alpha S^{(1)}_{[\alpha+1]} +
S^{(2)}_\alpha S^{(2)}_{[\alpha+1]})\right)$. -/
noncomputable def xxzRingHamiltonian (L : ℕ) (q : ℝ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L,
    ((1 / 4 : ℂ) • LinearMap.id - spinZ α ∘ₗ spinZ (finRotate L α) -
      ((2 / (q + q⁻¹) : ℝ) : ℂ) •
        (spinX α ∘ₗ spinX (finRotate L α) + spinY α ∘ₗ spinY (finRotate L α)))

lemma ringHamiltonian_def (L : ℕ) :
    ringHamiltonian L = ∑ α : Fin L, heisenbergBond α (finRotate L α) := by rfl

lemma openChainHamiltonian_def (L : ℕ) :
    openChainHamiltonian L =
      ∑ α : Fin (L - 1), heisenbergBond ⟨α.1, by omega⟩ ⟨α.1 + 1, by omega⟩ := by rfl

lemma graphHamiltonian_def {L : ℕ} (G : SimpleGraph (Fin L)) [DecidableRel G.Adj] :
    graphHamiltonian G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun α β ↦ heisenbergBond α β, fun α β ↦ heisenbergBond_comm α β⟩ e := by rfl

lemma xxzRingHamiltonian_def (L : ℕ) (q : ℝ) :
    xxzRingHamiltonian L q = ∑ α : Fin L,
      ((1 / 4 : ℂ) • LinearMap.id - spinZ α ∘ₗ spinZ (finRotate L α) -
        ((2 / (q + q⁻¹) : ℝ) : ℂ) •
          (spinX α ∘ₗ spinX (finRotate L α) + spinY α ∘ₗ spinY (finRotate L α))) := by rfl

/-- At the isotropic point $q = 1$, the XXZ spin-ring Hamiltonian reduces to the ferromagnetic
Heisenberg spin-ring Hamiltonian $H^{\mathrm{FM}}(T_L)$. -/
lemma xxzRingHamiltonian_one (L : ℕ) : xxzRingHamiltonian L 1 = ringHamiltonian L := by
  rw [xxzRingHamiltonian_def, ringHamiltonian_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 : (2 / ((1 : ℝ) + (1 : ℝ)⁻¹) : ℝ) = 1 := by norm_num
  rw [h1, Complex.ofReal_one, one_smul, heisenbergBond_def]
  abel

/-- Equivalent ladder form of $H^{\mathrm{FM}}(T_L)$ (Section 1, lines 181–185). -/
theorem ringHamiltonian_eq_ladder (L : ℕ) :
    ringHamiltonian L = ∑ α : Fin L,
      ((1 / 4 : ℂ) • LinearMap.id - spinZ α ∘ₗ spinZ (finRotate L α) -
        (1 / 2 : ℂ) • (spinPlus α ∘ₗ spinMinus (finRotate L α)) -
        (1 / 2 : ℂ) • (spinMinus α ∘ₗ spinPlus (finRotate L α))) := by
  rw [ringHamiltonian_def]
  exact Finset.sum_congr rfl fun α _ ↦ heisenbergBond_eq_ladder α (finRotate L α)

lemma isSymmetric_ringHamiltonian (L : ℕ) : (ringHamiltonian L).IsSymmetric :=
  isSymmetric_finset_sum Finset.univ _ fun α _ ↦ isSymmetric_heisenbergBond α (finRotate L α)

lemma isSymmetric_openChainHamiltonian (L : ℕ) : (openChainHamiltonian L).IsSymmetric :=
  isSymmetric_finset_sum Finset.univ _ fun _ _ ↦ isSymmetric_heisenbergBond _ _

lemma isSymmetric_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L)) [DecidableRel G.Adj] :
    (graphHamiltonian G).IsSymmetric := by
  refine isSymmetric_finset_sum G.edgeFinset _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ α β => exact isSymmetric_heisenbergBond α β

private lemma commutatorOp_sum_right {ι : Type*} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (s : Finset ι) (A : H →ₗ[ℂ] H) (f : ι → H →ₗ[ℂ] H)
    (hf : ∀ i ∈ s, commutatorOp A (f i) = 0) :
    commutatorOp A (∑ i ∈ s, f i) = 0 := by
  rw [commutatorOp_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simpa [commutatorOp_def] using hf i hi

/-- Total spin and Casimir operators commute with $H^{\mathrm{FM}}(T_L)$,
$H^{\mathrm{FM}}(C_L)$, and $H^{\mathrm{FM}}(\mathcal{G})$ (Section 1, lines 195–200). -/
lemma commutatorOp_totalSpinX_ringHamiltonian (L : ℕ) :
    commutatorOp (totalSpinX L) (ringHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun α _ ↦ commutatorOp_totalSpinX_heisenbergBond α _

lemma commutatorOp_totalSpinY_ringHamiltonian (L : ℕ) :
    commutatorOp (totalSpinY L) (ringHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun α _ ↦ commutatorOp_totalSpinY_heisenbergBond α _

lemma commutatorOp_totalSpinZ_ringHamiltonian (L : ℕ) :
    commutatorOp (totalSpinZ L) (ringHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun α _ ↦ commutatorOp_totalSpinZ_heisenbergBond α _

lemma commutatorOp_totalSpinPlus_ringHamiltonian (L : ℕ) :
    commutatorOp (totalSpinPlus L) (ringHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun α _ ↦ commutatorOp_totalSpinPlus_heisenbergBond α _

lemma commutatorOp_totalSpinMinus_ringHamiltonian (L : ℕ) :
    commutatorOp (totalSpinMinus L) (ringHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun α _ ↦ commutatorOp_totalSpinMinus_heisenbergBond α _

lemma commutatorOp_casimirOp_ringHamiltonian (L : ℕ) :
    commutatorOp (casimirOp L) (ringHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun α _ ↦ commutatorOp_casimirOp_heisenbergBond α _

lemma commutatorOp_totalSpinX_openChainHamiltonian (L : ℕ) :
    commutatorOp (totalSpinX L) (openChainHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun _ _ ↦ commutatorOp_totalSpinX_heisenbergBond _ _

lemma commutatorOp_totalSpinY_openChainHamiltonian (L : ℕ) :
    commutatorOp (totalSpinY L) (openChainHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun _ _ ↦ commutatorOp_totalSpinY_heisenbergBond _ _

lemma commutatorOp_totalSpinZ_openChainHamiltonian (L : ℕ) :
    commutatorOp (totalSpinZ L) (openChainHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun _ _ ↦ commutatorOp_totalSpinZ_heisenbergBond _ _

lemma commutatorOp_totalSpinPlus_openChainHamiltonian (L : ℕ) :
    commutatorOp (totalSpinPlus L) (openChainHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun _ _ ↦ commutatorOp_totalSpinPlus_heisenbergBond _ _

lemma commutatorOp_totalSpinMinus_openChainHamiltonian (L : ℕ) :
    commutatorOp (totalSpinMinus L) (openChainHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun _ _ ↦ commutatorOp_totalSpinMinus_heisenbergBond _ _

lemma commutatorOp_casimirOp_openChainHamiltonian (L : ℕ) :
    commutatorOp (casimirOp L) (openChainHamiltonian L) = 0 :=
  commutatorOp_sum_right _ _ _ fun _ _ ↦ commutatorOp_casimirOp_heisenbergBond _ _

lemma commutatorOp_totalSpinX_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] :
    commutatorOp (totalSpinX L) (graphHamiltonian G) = 0 := by
  refine commutatorOp_sum_right _ _ _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ α β => exact commutatorOp_totalSpinX_heisenbergBond α β

lemma commutatorOp_totalSpinY_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] :
    commutatorOp (totalSpinY L) (graphHamiltonian G) = 0 := by
  refine commutatorOp_sum_right _ _ _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ α β => exact commutatorOp_totalSpinY_heisenbergBond α β

lemma commutatorOp_totalSpinZ_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] :
    commutatorOp (totalSpinZ L) (graphHamiltonian G) = 0 := by
  refine commutatorOp_sum_right _ _ _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ α β => exact commutatorOp_totalSpinZ_heisenbergBond α β

lemma commutatorOp_totalSpinPlus_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] :
    commutatorOp (totalSpinPlus L) (graphHamiltonian G) = 0 := by
  refine commutatorOp_sum_right _ _ _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ α β => exact commutatorOp_totalSpinPlus_heisenbergBond α β

lemma commutatorOp_totalSpinMinus_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] :
    commutatorOp (totalSpinMinus L) (graphHamiltonian G) = 0 := by
  refine commutatorOp_sum_right _ _ _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ α β => exact commutatorOp_totalSpinMinus_heisenbergBond α β

lemma commutatorOp_casimirOp_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] :
    commutatorOp (casimirOp L) (graphHamiltonian G) = 0 := by
  refine commutatorOp_sum_right _ _ _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ α β => exact commutatorOp_casimirOp_heisenbergBond α β

/-- For $L \ne 1$, `finRotate L` has no fixed points. -/
lemma finRotate_ne_self {L : ℕ} (hL : L ≠ 1) (α : Fin L) : α ≠ finRotate L α := by
  cases L with
  | zero => exact Fin.elim0 α
  | succ m =>
    cases m with
    | zero => exact absurd rfl hL
    | succ k =>
      intro h
      have hv := congr_arg Fin.val h
      by_cases hlast : α = Fin.last (k + 1)
      · subst hlast
        simp at hv
      · rw [coe_finRotate_of_ne_last hlast] at hv
        omega

/-- Positivity and upper bound $0 \le \langle\psi, H^{\mathrm{FM}}(T_L)\psi\rangle \le L\|\psi\|^2$
for $L \ne 1$. -/
lemma re_inner_ringHamiltonian_nonneg {L : ℕ} (hL : L ≠ 1) (ψ : QubitSpace L) :
    0 ≤ (⟪ψ, ringHamiltonian L ψ⟫_ℂ).re := by
  rw [ringHamiltonian_def, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun α _ ↦ re_inner_heisenbergBond_nonneg (finRotate_ne_self hL α) ψ

lemma re_inner_ringHamiltonian_le {L : ℕ} (hL : L ≠ 1) (ψ : QubitSpace L) :
    (⟪ψ, ringHamiltonian L ψ⟫_ℂ).re ≤ (L : ℝ) * ‖ψ‖ ^ 2 := by
  rw [ringHamiltonian_def, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  calc
    ∑ α : Fin L, (⟪ψ, heisenbergBond α (finRotate L α) ψ⟫_ℂ).re
        ≤ ∑ _α : Fin L, ‖ψ‖ ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ re_inner_heisenbergBond_le_norm_sq (finRotate_ne_self hL α) ψ
    _ = (L : ℝ) * ‖ψ‖ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]

lemma re_inner_openChainHamiltonian_nonneg (L : ℕ) (ψ : QubitSpace L) :
    0 ≤ (⟪ψ, openChainHamiltonian L ψ⟫_ℂ).re := by
  rw [openChainHamiltonian_def, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun α _ ↦ re_inner_heisenbergBond_nonneg ?_ ψ
  intro h; have := congr_arg Fin.val h; simp at this

lemma re_inner_openChainHamiltonian_le (L : ℕ) (ψ : QubitSpace L) :
    (⟪ψ, openChainHamiltonian L ψ⟫_ℂ).re ≤ (L : ℝ) * ‖ψ‖ ^ 2 := by
  rw [openChainHamiltonian_def, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  calc
    ∑ α : Fin (L - 1), (⟪ψ, heisenbergBond ⟨α.1, by omega⟩ ⟨α.1 + 1, by omega⟩ ψ⟫_ℂ).re
        ≤ ∑ _α : Fin (L - 1), ‖ψ‖ ^ 2 := by
          refine Finset.sum_le_sum fun α _ ↦ re_inner_heisenbergBond_le_norm_sq ?_ ψ
          intro h; have := congr_arg Fin.val h; simp at this
    _ = ((L - 1 : ℕ) : ℝ) * ‖ψ‖ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
    _ ≤ (L : ℝ) * ‖ψ‖ ^ 2 := by
          gcongr
          exact_mod_cast Nat.sub_le L 1

/-- Decomposition of the ring Hamiltonian as open chain plus the wrap-around bond $(L-1, 0)$
for $L \ge 2$. -/
lemma ringHamiltonian_eq_openChain_add_wrap {L : ℕ} (hL : 2 ≤ L) :
    ringHamiltonian L =
      openChainHamiltonian L + heisenbergBond ⟨L - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [ringHamiltonian_def, openChainHamiltonian_def]
  have hcast : ∀ n : ℕ, (h : n + 1 = L) →
      ∑ α : Fin L, heisenbergBond α (finRotate L α) =
        (∑ α : Fin n, heisenbergBond ⟨α.1, by omega⟩ ⟨α.1 + 1, by omega⟩) +
          heisenbergBond ⟨n, by omega⟩ ⟨0, by omega⟩ := by
    rintro n rfl
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      apply Fin.ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last α)]
      rfl
    · congr 1
      rw [finRotate_last]; rfl
  have hL' : (L - 1) + 1 = L := Nat.sub_add_cancel (by omega)
  exact hcast (L - 1) hL'

/-- Translation commutes with $H^{\mathrm{FM}}(T_L)$. -/
lemma translationOp_comp_ringHamiltonian (L : ℕ) :
    translationOp L ∘ₗ ringHamiltonian L = ringHamiltonian L ∘ₗ translationOp L := by
  rw [ringHamiltonian_def, linearMap_comp_sum, linearMap_sum_comp, translationOp_def]
  rw [← Equiv.sum_comp (finRotate L).symm
    (fun α ↦ heisenbergBond α (finRotate L α) ∘ₗ permOp (finRotate L).symm)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hr : finRotate L ((finRotate L).symm α) = (finRotate L).symm (finRotate L α) := by
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [hr]
  exact permOp_comp_heisenbergBond (finRotate L).symm α (finRotate L α)

/-- Reflection commutes with $H^{\mathrm{FM}}(T_L)$. -/
lemma reflectionOp_comp_ringHamiltonian (L : ℕ) :
    reflectionOp L ∘ₗ ringHamiltonian L = ringHamiltonian L ∘ₗ reflectionOp L := by
  rw [ringHamiltonian_def, linearMap_comp_sum, linearMap_sum_comp, reflectionOp_def]
  let e : Equiv.Perm (Fin L) := (finRotate L).trans Fin.revPerm
  rw [← Equiv.sum_comp e (fun α ↦ heisenbergBond α (finRotate L α) ∘ₗ permOp Fin.revPerm)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have he1 : e α = Fin.revPerm (finRotate L α) := rfl
  have he2 : finRotate L (e α) = Fin.revPerm α := by
    rw [he1, revPerm_finRotate L α, Equiv.apply_symm_apply]
  rw [he2, he1, heisenbergBond_comm (Fin.revPerm (finRotate L α)) (Fin.revPerm α)]
  exact permOp_comp_heisenbergBond Fin.revPerm α (finRotate L α)

/-- Spin flip commutes with $H^{\mathrm{FM}}(T_L)$. -/
lemma spinFlipOp_comp_ringHamiltonian (L : ℕ) :
    spinFlipOp L ∘ₗ ringHamiltonian L = ringHamiltonian L ∘ₗ spinFlipOp L := by
  rw [ringHamiltonian_def, linearMap_comp_sum, linearMap_sum_comp]
  exact Finset.sum_congr rfl fun α _ ↦ spinFlipOp_comp_heisenbergBond α (finRotate L α)

/-- Shifted reflection-flip $U = \mathcal{T}\mathcal{R}\mathcal{F}$ commutes with
$H^{\mathrm{FM}}(T_L)$. -/
lemma shiftedReflectFlipOp_comp_ringHamiltonian (L : ℕ) :
    shiftedReflectFlipOp L ∘ₗ ringHamiltonian L =
      ringHamiltonian L ∘ₗ shiftedReflectFlipOp L := by
  rw [shiftedReflectFlipOp_def]
  calc
    (translationOp L ∘ₗ reflectionOp L ∘ₗ spinFlipOp L) ∘ₗ ringHamiltonian L
        = translationOp L ∘ₗ reflectionOp L ∘ₗ (spinFlipOp L ∘ₗ ringHamiltonian L) := by
          simp only [LinearMap.comp_assoc]
    _ = translationOp L ∘ₗ (reflectionOp L ∘ₗ ringHamiltonian L) ∘ₗ spinFlipOp L := by
          rw [spinFlipOp_comp_ringHamiltonian]; simp only [LinearMap.comp_assoc]
    _ = (translationOp L ∘ₗ ringHamiltonian L) ∘ₗ reflectionOp L ∘ₗ spinFlipOp L := by
          rw [reflectionOp_comp_ringHamiltonian]; simp only [LinearMap.comp_assoc]
    _ = ringHamiltonian L ∘ₗ (translationOp L ∘ₗ reflectionOp L ∘ₗ spinFlipOp L) := by
          rw [translationOp_comp_ringHamiltonian]; simp only [LinearMap.comp_assoc]

end Hamiltonians

end Papers.arxiv_2307_12773
