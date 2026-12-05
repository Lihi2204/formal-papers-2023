module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hajłasz, Armin Schikorra, "On the
   Gromov non-embedding theorem", arXiv:2303.12960, https://arxiv.org/abs/2303.12960, DOI:
   https://doi.org/10.1090/proc/17688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12960.Defs

import PaperLib.LinearAlgebra.Alternating.Basis
import TauCeti.Analysis.Normed.Module.Alternating.Dual
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# Linear Hard Lefschetz and Contact Form Decomposition

This module proves the algebraic and smooth decomposition results for differential forms on
`ℝ^{2n}` and `ℝ^{2n+1}` used in Hajłasz–Schikorra (`arXiv:2303.12960`):
* Linear Hard Lefschetz isomorphism: the wedge product with the standard symplectic form
  `ω ∧ · : ⋀^{n-1}(ℝ^{2n})^* → ⋀^{n+1}(ℝ^{2n})^*` is an isomorphism (`symplecticWedge_bijective`,
  `symplecticWedgeEquiv`).
* Smooth contact form decomposition: every smooth `(n+1)`-form `κ` on `ℝ^{2n+1}` decomposes as
  `κ = α ∧ β + dα ∧ δ` with smooth horizontal forms `β, δ` vanishing wherever `κ` vanishes and
  satisfying `tsupport β ∪ tsupport δ = tsupport κ` (`contactForm_decomposition`).

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_12960

/-! ### Alternating-Form Interior Product and Splitting Helpers -/

section SplittingHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `k`-form vanishes along `e : E` if it vanishes whenever `e` appears among its inputs. -/
private def VanishesAt (e : E) {k : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ (v : Fin k → E), (∃ i, v i = e) → φ v = 0

private lemma vanishesAt_add {e : E} {k : ℕ} {φ ψ : E [⋀^Fin k]→L[ℝ] ℝ}
    (hφ : VanishesAt e φ) (hψ : VanishesAt e ψ) : VanishesAt e (φ + ψ) := fun v hv ↦ by
  simp [hφ v hv, hψ v hv]

private lemma vanishesAt_sub {e : E} {k : ℕ} {φ ψ : E [⋀^Fin k]→L[ℝ] ℝ}
    (hφ : VanishesAt e φ) (hψ : VanishesAt e ψ) : VanishesAt e (φ - ψ) := fun v hv ↦ by
  simp [hφ v hv, hψ v hv]

private lemma vanishesAt_domDomCongr {e : E} {a b : ℕ} (eqv : Fin a ≃ Fin b)
    {φ : E [⋀^Fin a]→L[ℝ] ℝ} (hφ : VanishesAt e φ) : VanishesAt e (φ.domDomCongr eqv) := by
  intro v ⟨i, hi⟩
  rw [ContinuousAlternatingMap.domDomCongr_apply]
  exact hφ (v ∘ eqv) ⟨eqv.symm i, by simp [hi]⟩

private lemma vanishesAt_curryLeft_self {k : ℕ} (e : E) (φ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    VanishesAt e (φ.curryLeft e) := by
  intro v ⟨i, hi⟩
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  exact φ.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp [hi]) (Fin.succ_ne_zero i).symm

private lemma vanishesAt_curryLeft_other {k : ℕ} {e₁ e₂ : E} {φ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hφ : VanishesAt e₁ φ) : VanishesAt e₁ (φ.curryLeft e₂) := fun v ⟨i, hi⟩ ↦ by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]; exact hφ _ ⟨i.succ, by simp [hi]⟩

private lemma vanishesAt_iff_curryLeft_eq_zero {k : ℕ} (e : E)
    (φ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) : VanishesAt e φ ↔ φ.curryLeft e = 0 := by
  constructor
  · intro h; ext v; rw [ContinuousAlternatingMap.curryLeft_apply_apply]; exact h _ ⟨0, rfl⟩
  · intro h v ⟨i, hi⟩
    let w : Fin k → E := fun j ↦ v (Equiv.swap (0 : Fin (k + 1)) i j.succ)
    have hswap : v = Matrix.vecCons e w ∘ Equiv.swap (0 : Fin (k + 1)) i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · by_cases hj0 : j = 0
        · subst hj0; obtain ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero (Ne.symm hj); simp [w, hm]
        · obtain ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero hj0
          have hsw : Equiv.swap (0 : Fin (k + 1)) i j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj
          rw [Function.comp_apply, hsw, hm, Matrix.cons_val_succ]; simp [w, ← hm, hsw]
    have hperm : φ (Matrix.vecCons e w ∘ Equiv.swap (0 : Fin (k + 1)) i) =
        Equiv.Perm.sign (Equiv.swap (0 : Fin (k + 1)) i) • φ (Matrix.vecCons e w) :=
      φ.toAlternatingMap.map_perm (Matrix.vecCons e w) (Equiv.swap 0 i)
    have h0 : φ (Matrix.vecCons e w) = 0 := by
      simpa [ContinuousAlternatingMap.curryLeft_apply_apply] using
        congrArg (fun f : E [⋀^Fin k]→L[ℝ] ℝ ↦ f w) h
    rw [hswap, hperm, h0, smul_zero]

private lemma vanishesAt_wedge {e : E} {k l : ℕ}
    {φ : E [⋀^Fin k]→L[ℝ] ℝ} {ψ : E [⋀^Fin l]→L[ℝ] ℝ}
    (hφ : VanishesAt e φ) (hψ : VanishesAt e ψ) : VanishesAt e (φ.wedge ψ) := by
  intro v ⟨i, hi⟩
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  suffices hsum : ∀ σ : Equiv.Perm (Fin (k + l)),
      (ContinuousLinearMap.mul ℝ ℝ) (φ (fun a ↦ v (σ (Fin.castAdd l a))))
        (ψ (fun b ↦ v (σ (Fin.natAdd k b)))) = 0 by simp [hsum]
  intro σ
  by_cases hj : (σ.symm i).val < k
  · have ha : Fin.castAdd l ⟨(σ.symm i).val, hj⟩ = σ.symm i := by ext; rfl
    have h0 : φ (fun a ↦ v (σ (Fin.castAdd l a))) = 0 :=
      hφ _ ⟨⟨(σ.symm i).val, hj⟩, by simp [ha, hi]⟩
    simp [h0]
  · have hb : Fin.natAdd k ⟨(σ.symm i).val - k, by omega⟩ = σ.symm i := by ext; dsimp; omega
    have h0 : ψ (fun b ↦ v (σ (Fin.natAdd k b))) = 0 :=
      hψ _ ⟨⟨(σ.symm i).val - k, by omega⟩, by simp [hb, hi]⟩
    simp [h0]

private lemma vanishesAt_compContinuousLinearMap
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' →L[ℝ] E} {e : E'} (he : f e = 0) {k : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    VanishesAt e (φ.compContinuousLinearMap f) := fun v ⟨i, hi⟩ ↦ by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact φ.map_coord_zero i (by simp [hi, he])

private lemma eq_comp_of_vanishesAt {k : ℕ} {e : E} {φ : E [⋀^Fin k]→L[ℝ] ℝ}
    (hφ : VanishesAt e φ) (L : E →L[ℝ] E) (hL : ∀ x, ∃ c : ℝ, x = L x + c • e) :
    φ = φ.compContinuousLinearMap L := by
  have hstep : ∀ (m : ℕ), m ≤ k → ∀ (v : Fin k → E),
      φ v = φ (fun j ↦ if j.val < m then L (v j) else v j) := by
    intro m; induction m with
    | zero => intro _ v; simp
    | succ m ih =>
      intro hm v; rw [ih (Nat.le_of_succ_le hm) v]
      let u : Fin k → E := fun j ↦ if j.val < m then L (v j) else v j
      let idx : Fin k := ⟨m, hm⟩
      obtain ⟨c, hc⟩ := hL (v idx)
      have hu_idx : u idx = L (v idx) + c • e := by
        dsimp only [u, idx]; simp only [lt_irrefl, ↓reduceIte]; exact hc
      have hupd_next : Function.update u idx (L (v idx)) =
          fun j : Fin k ↦ if j.val < m + 1 then L (v j) else v j := by
        ext j; by_cases hj : j = idx
        · subst hj; simp [idx]
        · have hne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
          simp [Function.update_of_ne hj, u, show (j.val < m + 1) ↔ (j.val < m) by omega]
      have hzero : φ (Function.update u idx e) = 0 := hφ _ ⟨idx, by simp⟩
      calc φ u = φ (Function.update u idx (L (v idx) + c • e)) := by
            rw [← hu_idx, Function.update_eq_self]
        _ = φ (Function.update u idx (L (v idx))) + c • φ (Function.update u idx e) := by
            rw [φ.map_update_add, φ.map_update_smul]
        _ = φ (fun j ↦ if j.val < m + 1 then L (v j) else v j) := by
            rw [hzero, smul_zero, add_zero, hupd_next]
  ext v; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hstep k le_rfl v]
  congr 1; ext j; simp [j.isLt]

private lemma curryLeft_wedge_one_domDomCongr {k : ℕ}
    (θ : E [⋀^Fin 1]→L[ℝ] ℝ) (e : E) {β : E [⋀^Fin k]→L[ℝ] ℝ} (hβ : VanishesAt e β) :
    ((θ.wedge β).domDomCongr (finCongr (show 1 + k = k + 1 by omega))).curryLeft e =
      θ ![e] • β := by
  cases k with
  | zero =>
    ext v
    rw [ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.domDomCongr_finCongr_apply, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    have hv1 : Matrix.vecCons e v ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega) = ![e] := by
      ext i; fin_cases i; rfl
    have hv0 : (0 : Fin 0 → E) = v := Subsingleton.elim _ _
    rw [hv1, hv0]; rfl
  | succ m =>
    ext v
    rw [ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.domDomCongr_finCongr_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    have hcons : Matrix.vecCons e v ∘ Fin.cast (show 1 + (m + 1) = m + 1 + 1 by omega) =
        Matrix.vecCons e (v ∘ Fin.cast (show 0 + 1 + m = m + 1 by omega)) := by
      ext i; cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        have hcast : Fin.cast (show 1 + (m + 1) = m + 1 + 1 by omega) j.succ =
            (Fin.cast (show 0 + 1 + m = m + 1 by omega) j).succ := by ext; rfl
        simp [hcast]
    rw [hcons, ← ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.curryLeft_pairedWedge,
      (vanishesAt_iff_curryLeft_eq_zero e β).1 hβ, ContinuousAlternatingMap.pairedWedge_zero_right]
    simp only [ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    have hθ : θ.curryLeft e 0 = θ ![e] := by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply]; congr 1; ext i; fin_cases i; rfl
    have hv : ((v ∘ Fin.cast (show 0 + 1 + m = m + 1 by omega)) ∘
        Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) ∘
        Fin.cast (show m + 1 = 0 + (m + 1) by omega) = v := by ext i; rfl
    simp [hv]

private lemma eq_zero_of_add_wedge_one_eq_zero {k : ℕ}
    {θ : E [⋀^Fin 1]→L[ℝ] ℝ} {e : E} (hθ : θ ![e] = 1)
    {ρ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ} {ψ : E [⋀^Fin k]→L[ℝ] ℝ}
    (hρ : VanishesAt e ρ) (hψ : VanishesAt e ψ)
    (h : AltAlgebra.of (k + 1) ρ + AltAlgebra.of 1 θ * AltAlgebra.of k ψ = 0) :
    ρ = 0 ∧ ψ = 0 := by
  have hsum : AltAlgebra.of (k + 1)
      (ρ + (θ.wedge ψ).domDomCongr (finCongr (show 1 + k = k + 1 by omega))) = 0 := by
    rw [map_add, AltAlgebra.of_domDomCongr, ← AltAlgebra.of_mul_of]; exact h
  have hform : ρ + (θ.wedge ψ).domDomCongr (finCongr (show 1 + k = k + 1 by omega)) = 0 :=
    AltAlgebra.of_injective (k + 1) (by rw [hsum, map_zero])
  have hcurry := congrArg (fun f : E [⋀^Fin (k + 1)]→L[ℝ] ℝ ↦ f.curryLeft e) hform
  rw [ContinuousAlternatingMap.curryLeft_add, ContinuousAlternatingMap.curryLeft_zero,
    add_apply, zero_apply, (vanishesAt_iff_curryLeft_eq_zero e ρ).1 hρ, zero_add,
    curryLeft_wedge_one_domDomCongr θ e hψ, hθ, one_smul] at hcurry
  refine ⟨?_, hcurry⟩
  rw [hcurry, ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_zero_right,
    ContinuousAlternatingMap.domDomCongr_zero, add_zero] at hform
  exact hform

private lemma decomp_one {k : ℕ}
    {θ : E [⋀^Fin 1]→L[ℝ] ℝ} {e : E} (hθ : θ ![e] = 1) (φ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    ∃ (ρ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (ψ : E [⋀^Fin k]→L[ℝ] ℝ),
      VanishesAt e ρ ∧ VanishesAt e ψ ∧
        AltAlgebra.of (k + 1) φ =
          AltAlgebra.of (k + 1) ρ + AltAlgebra.of 1 θ * AltAlgebra.of k ψ ∧
        (∀ e', VanishesAt e' φ → θ ![e'] = 0 → VanishesAt e' ρ ∧ VanishesAt e' ψ) := by
  let ψ : E [⋀^Fin k]→L[ℝ] ℝ := φ.curryLeft e
  let ρ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    φ - (θ.wedge ψ).domDomCongr (finCongr (show 1 + k = k + 1 by omega))
  have hψ : VanishesAt e ψ := vanishesAt_curryLeft_self e φ
  have hρ : VanishesAt e ρ := by
    rw [vanishesAt_iff_curryLeft_eq_zero]
    have hsub : ρ.curryLeft e = φ.curryLeft e -
        ((θ.wedge ψ).domDomCongr (finCongr (show 1 + k = k + 1 by omega))).curryLeft e := by
      ext v; simp [ρ, ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [hsub, curryLeft_wedge_one_domDomCongr θ e hψ, hθ, one_smul, sub_self]
  refine ⟨ρ, ψ, hρ, hψ, ?_, fun e' hφ' hθ' ↦ ?_⟩
  · rw [AltAlgebra.of_mul_of, ← AltAlgebra.of_domDomCongr (show 1 + k = k + 1 by omega), ← map_add]
    congr 1; simp [ρ]
  · have hθv : VanishesAt e' θ := fun v ⟨i, hi⟩ ↦ by
      have hv : v = ![e'] := by ext j; fin_cases j; fin_cases i; exact hi
      rw [hv, hθ']
    exact ⟨vanishesAt_sub hφ' (vanishesAt_domDomCongr _
      (vanishesAt_wedge hθv (vanishesAt_curryLeft_other hφ'))), vanishesAt_curryLeft_other hφ'⟩

end SplittingHelpers

/-! ### Algebraic Helpers in `AltAlgebra` -/

section AltAlgebraHelpers

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma of_one_mul_self (θ : E [⋀^Fin 1]→L[ℝ] ℝ) :
    AltAlgebra.of 1 θ * AltAlgebra.of 1 θ = 0 := by
  have h : AltAlgebra.of 1 θ * AltAlgebra.of 1 θ = -(AltAlgebra.of 1 θ * AltAlgebra.of 1 θ) := by
    have := AltAlgebra.of_mul_comm θ θ
    rw [mul_one, pow_one, Algebra.smul_def, map_neg, map_one, neg_one_mul] at this
    exact this
  have h2 : (2 : ℝ) • (AltAlgebra.of 1 θ * AltAlgebra.of 1 θ) = 0 := by
    rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

private lemma of_two_mul_comm (η : E [⋀^Fin 2]→L[ℝ] ℝ) {k : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    AltAlgebra.of 2 η * AltAlgebra.of k φ = AltAlgebra.of k φ * AltAlgebra.of 2 η := by
  rw [AltAlgebra.of_mul_comm, pow_mul]; norm_num

private lemma of_two_pow_eq (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℕ) :
    AltAlgebra.of 2 η ^ r = AltAlgebra.of (2 * r) (η.wedgePow r) := by
  rw [← EvenAltAlgebra.toAltAlgebra_of 1 η, ← map_pow, EvenAltAlgebra.of_one_pow,
    EvenAltAlgebra.toAltAlgebra_of]

private lemma of_two_pow_mul_comm (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℕ) {k : ℕ}
    (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    AltAlgebra.of 2 η ^ r * AltAlgebra.of k φ = AltAlgebra.of k φ * AltAlgebra.of 2 η ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, mul_assoc, of_two_mul_comm, ← mul_assoc, ih, mul_assoc]

private lemma wedgePow_compContinuousLinearMap
    {E' : Type*} [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E' →L[ℝ] E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℕ) :
    (η.compContinuousLinearMap f).wedgePow r = (η.wedgePow r).compContinuousLinearMap f := by
  induction r with
  | zero =>
    apply AltAlgebra.of_injective 0
    have h0 : η.wedgePow 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 :=
      AltAlgebra.of_injective 0 (by rw [← of_two_pow_eq η 0, pow_zero, AltAlgebra.one_eq_of_zero])
    rw [← of_two_pow_eq (η.compContinuousLinearMap f) 0, pow_zero, AltAlgebra.one_eq_of_zero, h0]
    congr 1
  | succ r ih =>
    apply AltAlgebra.of_injective (2 * (r + 1))
    have hstep : η.wedgePow (r + 1) = (η.wedgePow r).wedge η :=
      AltAlgebra.of_injective (2 * (r + 1))
        (by rw [← of_two_pow_eq η (r + 1), pow_succ, of_two_pow_eq η r, AltAlgebra.of_mul_of]; rfl)
    rw [← of_two_pow_eq (η.compContinuousLinearMap f) (r + 1), pow_succ,
      of_two_pow_eq (η.compContinuousLinearMap f) r, ih, AltAlgebra.of_mul_of,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap, hstep]
    rfl

private lemma add_pow_of_sq_zero {R : Type*} [Ring R] [Algebra ℝ R] {A B : R}
    (hcomm : A * B = B * A) (hsq : B * B = 0) (r : ℕ) :
    (A + B) ^ (r + 1) = A ^ (r + 1) + ((r + 1 : ℕ) : ℝ) • (A ^ r * B) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (A ^ r) B B, hsq, mul_zero, smul_zero, add_zero, mul_assoc (A ^ r) B A,
      ← hcomm, ← mul_assoc (A ^ r) A B, ← pow_succ, ← pow_succ, add_assoc]
    congr 1
    rw [show A ^ (r + 1) * B + ((r + 1 : ℕ) : ℝ) • (A ^ (r + 1) * B) =
        (1 + ((r + 1 : ℕ) : ℝ)) • (A ^ (r + 1) * B) by rw [add_smul, one_smul]]
    congr 1; push_cast; ring

private lemma mul_decomp_four {R : Type*} [Ring R] [Algebra ℝ R]
    {A dx dy a b c d : R} {r : ℕ}
    (hAdx : ∀ s, A ^ s * dx = dx * A ^ s) (hAdy : ∀ s, A ^ s * dy = dy * A ^ s)
    (hdx2 : dx * dx = 0) (hdy2 : dy * dy = 0) (hxy : dy * dx = -(dx * dy)) :
    (A + dx * dy) ^ (r + 1) * (a + dx * b + dy * c + (dx * dy) * d) =
      A ^ (r + 1) * a + dx * (A ^ (r + 1) * b) + dy * (A ^ (r + 1) * c) +
        (dx * dy) * (A ^ (r + 1) * d + ((r + 1 : ℕ) : ℝ) • (A ^ r * a)) := by
  have hBdx : (dx * dy) * dx = 0 := by
    rw [mul_assoc, hxy, mul_neg, ← mul_assoc, hdx2, zero_mul, neg_zero]
  have hBdy : (dx * dy) * dy = 0 := by rw [mul_assoc, hdy2, mul_zero]
  have hBsq : (dx * dy) * (dx * dy) = 0 := by rw [← mul_assoc (dx * dy), hBdx, zero_mul]
  have hAB (s : ℕ) : A ^ s * (dx * dy) = (dx * dy) * A ^ s := by
    rw [← mul_assoc, hAdx, mul_assoc, hAdy, ← mul_assoc]
  have hcomm : A * (dx * dy) = (dx * dy) * A := by simpa using hAB 1
  rw [add_pow_of_sq_zero hcomm hBsq r, add_mul, smul_mul_assoc, hAB, mul_assoc (dx * dy)]
  simp only [mul_add, ← mul_assoc, hAdx, hAdy, hAB, hBdx, hBdy, hBsq, zero_mul, add_zero,
    ← mul_smul_comm]
  abel

end AltAlgebraHelpers

/-! ### Splitting `ℝ^{2(n+1)} = ℝ^{2n} × ℝ^2` and Hard Lefschetz (Lemma 2.4 / `T8`) -/

section HardLefschetz

private def sympProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin (2 * n) ↦
        if _ : i.val < n then v ⟨i.val, by omega⟩ else v ⟨i.val + 1, by omega⟩)
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> rfl
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> rfl }

private def sympIncl (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin (2 * (n + 1)) ↦
        if _ : i.val < n then v ⟨i.val, by omega⟩
        else if _ : i.val = n then 0
        else if _ : i.val < 2 * n + 1 then v ⟨i.val - 1, by omega⟩
        else 0)
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }

private def sympEx (n : ℕ) : EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
  EuclideanSpace.single (sympXIdx (n + 1) (Fin.last n)) 1

private def sympEy (n : ℕ) : EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
  EuclideanSpace.single (sympYIdx (n + 1) (Fin.last n)) 1

private def sympDx (n : ℕ) : EuclideanSpace ℝ (Fin (2 * (n + 1))) [⋀^Fin 1]→L[ℝ] ℝ :=
  coordOneForm (sympXIdx (n + 1) (Fin.last n))

private def sympDy (n : ℕ) : EuclideanSpace ℝ (Fin (2 * (n + 1))) [⋀^Fin 1]→L[ℝ] ℝ :=
  coordOneForm (sympYIdx (n + 1) (Fin.last n))

private lemma sympProj_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * (n + 1)))) (i : Fin (2 * n)) :
    sympProj n v i = if _ : i.val < n then v ⟨i.val, by omega⟩ else v ⟨i.val + 1, by omega⟩ := rfl

private lemma sympIncl_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) (i : Fin (2 * (n + 1))) :
    sympIncl n v i =
      if _ : i.val < n then v ⟨i.val, by omega⟩
      else if _ : i.val = n then 0
      else if _ : i.val < 2 * n + 1 then v ⟨i.val - 1, by omega⟩
      else 0 := rfl

private lemma sympProj_sympXIdx (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * (n + 1)))) (j : Fin n) :
    sympProj n v (sympXIdx n j) = v (sympXIdx (n + 1) j.castSucc) := by
  rw [sympProj_apply]; split_ifs with h
  · exact congrArg (v ·) (Fin.ext (by simp))
  · exfalso; exact h (by simp [j.isLt])

private lemma sympProj_sympYIdx (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * (n + 1)))) (j : Fin n) :
    sympProj n v (sympYIdx n j) = v (sympYIdx (n + 1) j.castSucc) := by
  rw [sympProj_apply]; split_ifs with h
  · exfalso; simp only [sympYIdx_val] at h; omega
  · exact congrArg (v ·) (Fin.ext (by simp; omega))

private lemma sympProj_sympIncl (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    sympProj n (sympIncl n v) = v := by
  ext i; simp only [sympProj_apply, sympIncl_apply]
  split_ifs <;> first | omega | rfl

private lemma sympXIdx_ne_sympYIdx (n : ℕ) (i j : Fin n) : sympXIdx n i ≠ sympYIdx n j := by
  intro h; have := congrArg Fin.val h; simp only [sympXIdx_val, sympYIdx_val] at this; omega

private lemma sympProj_sympEx (n : ℕ) : sympProj n (sympEx n) = 0 := by
  ext i; simp only [sympProj_apply, PiLp.zero_apply]
  split_ifs with h
  · simp [sympEx, Fin.ext_iff, (show i.val ≠ n by omega)]
  · simp [sympEx, Fin.ext_iff, (show i.val + 1 ≠ n by omega)]

private lemma sympProj_sympEy (n : ℕ) : sympProj n (sympEy n) = 0 := by
  ext i; simp only [sympProj_apply, PiLp.zero_apply]
  split_ifs with h
  · simp [sympEy, Fin.ext_iff]; omega
  · simp [sympEy, Fin.ext_iff]; omega

private lemma sympDx_ex (n : ℕ) : sympDx n ![sympEx n] = 1 := by simp [sympDx, sympEx]

private lemma sympDy_ex (n : ℕ) : sympDy n ![sympEx n] = 0 := by
  simp [sympDy, sympEx, (sympXIdx_ne_sympYIdx (n + 1) _ _).symm]

private lemma sympDy_ey (n : ℕ) : sympDy n ![sympEy n] = 1 := by simp [sympDy, sympEy]

private lemma eq_pullback_of_vanishesAt_ex_ey {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin (2 * (n + 1))) [⋀^Fin k]→L[ℝ] ℝ}
    (hx : VanishesAt (sympEx n) φ) (hy : VanishesAt (sympEy n) φ) :
    φ = (φ.compContinuousLinearMap (sympIncl n)).compContinuousLinearMap (sympProj n) := by
  let L₁ : EuclideanSpace ℝ (Fin (2 * (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
    ContinuousLinearMap.id ℝ _ -
      (EuclideanSpace.proj (sympXIdx (n + 1) (Fin.last n))).smulRight (sympEx n)
  let L₂ : EuclideanSpace ℝ (Fin (2 * (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
    ContinuousLinearMap.id ℝ _ -
      (EuclideanSpace.proj (sympYIdx (n + 1) (Fin.last n))).smulRight (sympEy n)
  have h1 := eq_comp_of_vanishesAt hx L₁ fun x ↦ ⟨x (sympXIdx (n + 1) (Fin.last n)), by
    simp [L₁, EuclideanSpace.proj]⟩
  have h2 := eq_comp_of_vanishesAt hy L₂ fun x ↦ ⟨x (sympYIdx (n + 1) (Fin.last n)), by
    simp [L₂, EuclideanSpace.proj]⟩
  have hcomp : ∀ x, L₂ (L₁ x) = sympIncl n (sympProj n x) := by
    intro x; ext i
    simp only [L₁, L₂, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.proj, PiLp.proj_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sympEx,
      sympEy, sympIncl_apply, sympProj_apply]
    split_ifs with h1 h2 h3 h4
    · have hne1 : i ≠ sympXIdx (n + 1) (Fin.last n) := by simp [Fin.ext_iff]; omega
      have hne2 : i ≠ sympYIdx (n + 1) (Fin.last n) := by simp [Fin.ext_iff]; omega
      simp [hne1, hne2]
    · have heq1 : i = sympXIdx (n + 1) (Fin.last n) := by ext; simp [h2]
      simp [heq1, sympXIdx_ne_sympYIdx (n + 1)]
    · omega
    · have hne1 : i ≠ sympXIdx (n + 1) (Fin.last n) := by simp [Fin.ext_iff]; omega
      have hne2 : i ≠ sympYIdx (n + 1) (Fin.last n) := by simp [Fin.ext_iff]; omega
      have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * (n + 1))) = i := by ext; dsimp; omega
      simp [hne1, hne2, hi]
    · have heq2 : i = sympYIdx (n + 1) (Fin.last n) := by ext; simp; omega
      simp [heq2, sympXIdx_ne_sympYIdx (n + 1)]
  ext v
  have h12 : φ v = φ (L₂ ∘ (L₁ ∘ v)) := by
    calc φ v = (φ.compContinuousLinearMap L₁) v := congrArg (· v) h1
      _ = φ (L₁ ∘ v) := rfl
      _ = (φ.compContinuousLinearMap L₂) (L₁ ∘ v) := congrArg (· (L₁ ∘ v)) h2
      _ = φ (L₂ ∘ (L₁ ∘ v)) := rfl
  rw [h12]; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg φ (funext fun j ↦ hcomp (v j))

private lemma symplecticForm_succ (n : ℕ) :
    symplecticForm (n + 1) =
      (symplecticForm n).compContinuousLinearMap (sympProj n) + (sympDx n).wedge (sympDy n) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hcomp : sympProj n ∘ ![v 0, v 1] = ![sympProj n (v 0), sympProj n (v 1)] := by
    ext i; fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp, symplecticForm_apply_pair,
    ContinuousAlternatingMap.wedge_apply_one_one, sympDx, sympDy, coordOneForm_apply,
    Matrix.cons_val_zero, sympProj_sympXIdx, sympProj_sympYIdx]
  rw [Fin.sum_univ_castSucc]

private lemma comp_sympProj_injective {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin k]→L[ℝ] ℝ}
    (h : φ.compContinuousLinearMap (sympProj n) = 0) : φ = 0 := by
  ext v
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    sympProj_sympIncl] using
    congrArg (fun f : EuclideanSpace ℝ (Fin (2 * (n + 1))) [⋀^Fin k]→L[ℝ] ℝ ↦
      f (sympIncl n ∘ v)) h

private lemma comp_zero {E E' : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup E'] [NormedSpace ℝ E'] {k : ℕ} (f : E' →L[ℝ] E) :
    (0 : E [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap f = 0 := by ext v; rfl

private lemma comp_smul {E E' : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup E'] [NormedSpace ℝ E'] {k : ℕ}
    (f : E' →L[ℝ] E) (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    (c • φ).compContinuousLinearMap f = c • φ.compContinuousLinearMap f := by ext v; rfl

private lemma of_domDomCongr_comp {n a b : ℕ} (h : a = b)
    (φ : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin a]→L[ℝ] ℝ) :
    AltAlgebra.of b ((φ.domDomCongr (finCongr h)).compContinuousLinearMap (sympProj n)) =
      AltAlgebra.of a (φ.compContinuousLinearMap (sympProj n)) := by
  have hc : (φ.domDomCongr (finCongr h)).compContinuousLinearMap (sympProj n) =
      (φ.compContinuousLinearMap (sympProj n)).domDomCongr (finCongr h) := by ext v; rfl
  rw [hc, AltAlgebra.of_domDomCongr]

private lemma pullback_pow_mul_of {n r k : ℕ}
    (φ : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin k]→L[ℝ] ℝ) :
    AltAlgebra.of 2 ((symplecticForm n).compContinuousLinearMap (sympProj n)) ^ r *
        AltAlgebra.of k (φ.compContinuousLinearMap (sympProj n)) =
      AltAlgebra.of (2 * r + k)
        ((((symplecticForm n).wedgePow r).wedge φ).compContinuousLinearMap (sympProj n)) := by
  rw [of_two_pow_eq, wedgePow_compContinuousLinearMap, AltAlgebra.of_mul_of,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap]

private lemma four_component_unique {n M : ℕ}
    {A : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (M + 2)]→L[ℝ] ℝ}
    {B C : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (M + 1)]→L[ℝ] ℝ}
    {D : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin M]→L[ℝ] ℝ}
    (h : AltAlgebra.of (M + 2) (A.compContinuousLinearMap (sympProj n)) +
      AltAlgebra.of 1 (sympDx n) *
        AltAlgebra.of (M + 1) (B.compContinuousLinearMap (sympProj n)) +
      AltAlgebra.of 1 (sympDy n) *
        AltAlgebra.of (M + 1) (C.compContinuousLinearMap (sympProj n)) +
      (AltAlgebra.of 1 (sympDx n) * AltAlgebra.of 1 (sympDy n)) *
        AltAlgebra.of M (D.compContinuousLinearMap (sympProj n)) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  let PA := A.compContinuousLinearMap (sympProj n)
  let PB := B.compContinuousLinearMap (sympProj n)
  let PC := C.compContinuousLinearMap (sympProj n)
  let PD := D.compContinuousLinearMap (sympProj n)
  let ρ := PA + ((sympDy n).wedge PC).domDomCongr (finCongr (show 1 + (M + 1) = M + 2 by omega))
  let ψ := PB + ((sympDy n).wedge PD).domDomCongr (finCongr (show 1 + M = M + 1 by omega))
  have hdyx : VanishesAt (sympEx n) (sympDy n) := fun v ⟨i, hi⟩ ↦ by
    have hv : v = ![sympEx n] := funext fun j ↦ by fin_cases j; fin_cases i; exact hi
    rw [hv, sympDy_ex]
  have hρx : VanishesAt (sympEx n) ρ := vanishesAt_add
    (vanishesAt_compContinuousLinearMap (sympProj_sympEx n) A)
    (vanishesAt_domDomCongr _ (vanishesAt_wedge hdyx
      (vanishesAt_compContinuousLinearMap (sympProj_sympEx n) C)))
  have hψx : VanishesAt (sympEx n) ψ := vanishesAt_add
    (vanishesAt_compContinuousLinearMap (sympProj_sympEx n) B)
    (vanishesAt_domDomCongr _ (vanishesAt_wedge hdyx
      (vanishesAt_compContinuousLinearMap (sympProj_sympEx n) D)))
  have hgrp : AltAlgebra.of (M + 2) ρ +
      AltAlgebra.of 1 (sympDx n) * AltAlgebra.of (M + 1) ψ = 0 := by
    have hρeq : AltAlgebra.of (M + 2) ρ =
        AltAlgebra.of (M + 2) PA + AltAlgebra.of 1 (sympDy n) * AltAlgebra.of (M + 1) PC := by
      simp only [ρ, map_add, AltAlgebra.of_domDomCongr, ← AltAlgebra.of_mul_of]
    have hψeq : AltAlgebra.of (M + 1) ψ =
        AltAlgebra.of (M + 1) PB + AltAlgebra.of 1 (sympDy n) * AltAlgebra.of M PD := by
      simp only [ψ, map_add, AltAlgebra.of_domDomCongr, ← AltAlgebra.of_mul_of]
    rw [hρeq, hψeq, mul_add (AltAlgebra.of 1 (sympDx n)),
      ← mul_assoc (AltAlgebra.of 1 (sympDx n)) (AltAlgebra.of 1 (sympDy n))]
    calc _ = AltAlgebra.of (M + 2) PA + AltAlgebra.of 1 (sympDx n) * AltAlgebra.of (M + 1) PB +
            AltAlgebra.of 1 (sympDy n) * AltAlgebra.of (M + 1) PC +
            AltAlgebra.of 1 (sympDx n) * AltAlgebra.of 1 (sympDy n) * AltAlgebra.of M PD := by abel
      _ = 0 := h
  obtain ⟨hρ0, hψ0⟩ := eq_zero_of_add_wedge_one_eq_zero (sympDx_ex n) hρx hψx hgrp
  have hAC : AltAlgebra.of (M + 2) PA +
      AltAlgebra.of 1 (sympDy n) * AltAlgebra.of (M + 1) PC = 0 := by
    simpa [ρ, map_add, AltAlgebra.of_domDomCongr, ← AltAlgebra.of_mul_of] using
      congrArg (AltAlgebra.of (M + 2)) hρ0
  have hBD : AltAlgebra.of (M + 1) PB + AltAlgebra.of 1 (sympDy n) * AltAlgebra.of M PD = 0 := by
    simpa [ψ, map_add, AltAlgebra.of_domDomCongr, ← AltAlgebra.of_mul_of] using
      congrArg (AltAlgebra.of (M + 1)) hψ0
  obtain ⟨hPA0, hPC0⟩ := eq_zero_of_add_wedge_one_eq_zero (sympDy_ey n)
    (vanishesAt_compContinuousLinearMap (sympProj_sympEy n) A)
    (vanishesAt_compContinuousLinearMap (sympProj_sympEy n) C) hAC
  obtain ⟨hPB0, hPD0⟩ := eq_zero_of_add_wedge_one_eq_zero (sympDy_ey n)
    (vanishesAt_compContinuousLinearMap (sympProj_sympEy n) B)
    (vanishesAt_compContinuousLinearMap (sympProj_sympEy n) D) hBD
  exact ⟨comp_sympProj_injective hPA0, comp_sympProj_injective hPB0,
    comp_sympProj_injective hPC0, comp_sympProj_injective hPD0⟩

private lemma symplecticForm_pow_mul_injective :
    ∀ (n k : ℕ), k ≤ n →
      ∀ (η : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin k]→L[ℝ] ℝ),
        AltAlgebra.of 2 (symplecticForm n) ^ (n - k) * AltAlgebra.of k η = 0 → η = 0 := by
  intro n; induction n with
  | zero =>
    intro k hk η h; obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp only [Nat.sub_zero, pow_zero, one_mul] at h
    exact AltAlgebra.of_injective 0 (by rw [h, map_zero])
  | succ n ih =>
    intro k hk η h
    by_cases hkn : k = n + 1
    · subst hkn; simp only [Nat.sub_self, pow_zero, one_mul] at h
      exact AltAlgebra.of_injective (n + 1) (by rw [h, map_zero])
    have hk_le : k ≤ n := by omega
    set r : ℕ := n - k
    rw [show n + 1 - k = r + 1 by omega, symplecticForm_succ, map_add,
      show AltAlgebra.of 2 ((sympDx n).wedge (sympDy n)) =
        AltAlgebra.of 1 (sympDx n) * AltAlgebra.of 1 (sympDy n) from
        (AltAlgebra.of_mul_of (sympDx n) (sympDy n)).symm] at h
    let A0 : AltAlgebra (EuclideanSpace ℝ (Fin (2 * (n + 1)))) :=
      AltAlgebra.of 2 ((symplecticForm n).compContinuousLinearMap (sympProj n))
    let dx : AltAlgebra (EuclideanSpace ℝ (Fin (2 * (n + 1)))) := AltAlgebra.of 1 (sympDx n)
    let dy : AltAlgebra (EuclideanSpace ℝ (Fin (2 * (n + 1)))) := AltAlgebra.of 1 (sympDy n)
    have hAdx (s : ℕ) : A0 ^ s * dx = dx * A0 ^ s := of_two_pow_mul_comm _ s _
    have hAdy (s : ℕ) : A0 ^ s * dy = dy * A0 ^ s := of_two_pow_mul_comm _ s _
    have hdx2 : dx * dx = 0 := of_one_mul_self (sympDx n)
    have hdy2 : dy * dy = 0 := of_one_mul_self (sympDy n)
    have hxy : dy * dx = -(dx * dy) := by
      have := AltAlgebra.of_mul_comm (sympDy n) (sympDx n)
      rw [mul_one, pow_one, Algebra.smul_def, map_neg, map_one, neg_one_mul] at this
      exact this
    cases k with
    | zero =>
      let α := η.compContinuousLinearMap (sympIncl n)
      have hηp : η = α.compContinuousLinearMap (sympProj n) :=
        eq_pullback_of_vanishesAt_ex_ey (fun _ ⟨i, _⟩ ↦ Fin.elim0 i) (fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
      have hmul := mul_decomp_four (a := AltAlgebra.of 0 (α.compContinuousLinearMap (sympProj n)))
        (b := 0) (c := 0) (d := 0) (r := r) hAdx hAdy hdx2 hdy2 hxy
      simp only [mul_zero, add_zero, zero_add] at hmul
      rw [hηp, hmul, pullback_pow_mul_of, pullback_pow_mul_of, ← map_smul, ← comp_smul] at h
      let A' := (((symplecticForm n).wedgePow (r + 1)).wedge α).domDomCongr
        (finCongr (show 2 * (r + 1) + 0 = 2 * r + 2 by omega))
      let D' := (((r + 1 : ℕ) : ℝ) • (((symplecticForm n).wedgePow r).wedge α)).domDomCongr
        (finCongr (show 2 * r + 0 = 2 * r by omega))
      have h4 : AltAlgebra.of (2 * r + 2) (A'.compContinuousLinearMap (sympProj n)) +
          dx * AltAlgebra.of (2 * r + 1) ((0 : EuclideanSpace ℝ (Fin (2 * n))
            [⋀^Fin (2 * r + 1)]→L[ℝ] ℝ).compContinuousLinearMap (sympProj n)) +
          dy * AltAlgebra.of (2 * r + 1) ((0 : EuclideanSpace ℝ (Fin (2 * n))
            [⋀^Fin (2 * r + 1)]→L[ℝ] ℝ).compContinuousLinearMap (sympProj n)) +
          (dx * dy) * AltAlgebra.of (2 * r) (D'.compContinuousLinearMap (sympProj n)) = 0 := by
        simp only [A', D', of_domDomCongr_comp, comp_zero, map_zero, mul_zero, add_zero]; exact h
      obtain ⟨_, _, _, hD0⟩ := four_component_unique h4
      have hα0 : α = 0 := ih 0 (Nat.zero_le n) α (by
        have hD1 : ((r + 1 : ℕ) : ℝ) • (((symplecticForm n).wedgePow r).wedge α) = 0 := by
          have := congrArg (AltAlgebra.of (2 * r)) hD0
          rw [AltAlgebra.of_domDomCongr, map_zero] at this
          exact AltAlgebra.of_injective (2 * r + 0) (by rw [this, map_zero])
        rw [show n - 0 = r by omega, of_two_pow_eq, AltAlgebra.of_mul_of,
          (smul_eq_zero.1 hD1).resolve_left (by positivity), map_zero])
      rw [hηp, hα0, comp_zero]
    | succ k' =>
      obtain ⟨ρ, ψ, hρx, hψx, hdec1, _⟩ := decomp_one (sympDx_ex n) η
      obtain ⟨ρ₀, γ₀, hρ₀y, hγ₀y, hdec2, hpres1⟩ := decomp_one (sympDy_ey n) ρ
      obtain ⟨hρ₀x, hγ₀x⟩ := hpres1 (sympEx n) hρx (sympDy_ex n)
      cases k' with
      | zero =>
        let α := ρ₀.compContinuousLinearMap (sympIncl n)
        let β := ψ.compContinuousLinearMap (sympIncl n)
        let γ := γ₀.compContinuousLinearMap (sympIncl n)
        have hη_dec : AltAlgebra.of 1 η =
            AltAlgebra.of 1 (α.compContinuousLinearMap (sympProj n)) +
            dx * AltAlgebra.of 0 (β.compContinuousLinearMap (sympProj n)) +
            dy * AltAlgebra.of 0 (γ.compContinuousLinearMap (sympProj n)) := by
          rw [hdec1, hdec2, eq_pullback_of_vanishesAt_ex_ey hρ₀x hρ₀y,
            eq_pullback_of_vanishesAt_ex_ey hψx (fun _ ⟨i, _⟩ ↦ Fin.elim0 i),
            eq_pullback_of_vanishesAt_ex_ey hγ₀x hγ₀y]; dsimp only [dx, dy]; abel
        have hmul := mul_decomp_four (a := AltAlgebra.of 1 (α.compContinuousLinearMap (sympProj n)))
          (b := AltAlgebra.of 0 (β.compContinuousLinearMap (sympProj n)))
          (c := AltAlgebra.of 0 (γ.compContinuousLinearMap (sympProj n))) (d := 0) (r := r)
          hAdx hAdy hdx2 hdy2 hxy
        simp only [mul_zero, add_zero, zero_add] at hmul
        rw [hη_dec, hmul, pullback_pow_mul_of, pullback_pow_mul_of, pullback_pow_mul_of,
          pullback_pow_mul_of, ← map_smul, ← comp_smul] at h
        let M := 2 * r + 1
        let A' := (((symplecticForm n).wedgePow (r + 1)).wedge α).domDomCongr
          (finCongr (show 2 * (r + 1) + 1 = M + 2 by omega))
        let B' := (((symplecticForm n).wedgePow (r + 1)).wedge β).domDomCongr
          (finCongr (show 2 * (r + 1) + 0 = M + 1 by omega))
        let C' := (((symplecticForm n).wedgePow (r + 1)).wedge γ).domDomCongr
          (finCongr (show 2 * (r + 1) + 0 = M + 1 by omega))
        let D' := (((r + 1 : ℕ) : ℝ) • (((symplecticForm n).wedgePow r).wedge α)).domDomCongr
          (finCongr (show 2 * r + 1 = M by omega))
        have h4 : AltAlgebra.of (M + 2) (A'.compContinuousLinearMap (sympProj n)) +
            dx * AltAlgebra.of (M + 1) (B'.compContinuousLinearMap (sympProj n)) +
            dy * AltAlgebra.of (M + 1) (C'.compContinuousLinearMap (sympProj n)) +
            (dx * dy) * AltAlgebra.of M (D'.compContinuousLinearMap (sympProj n)) = 0 := by
          simp only [A', B', C', D', of_domDomCongr_comp]; exact h
        obtain ⟨_, hB0', hC0', hD0'⟩ := four_component_unique h4
        have hβ0 : β = 0 := ih 0 (Nat.zero_le n) β (by
          rw [show n - 0 = r + 1 by omega, of_two_pow_eq, AltAlgebra.of_mul_of]
          have := congrArg (AltAlgebra.of (M + 1)) hB0'
          rwa [AltAlgebra.of_domDomCongr, map_zero] at this)
        have hγ0 : γ = 0 := ih 0 (Nat.zero_le n) γ (by
          rw [show n - 0 = r + 1 by omega, of_two_pow_eq, AltAlgebra.of_mul_of]
          have := congrArg (AltAlgebra.of (M + 1)) hC0'
          rwa [AltAlgebra.of_domDomCongr, map_zero] at this)
        have hα0 : α = 0 := ih 1 hk_le α (by
          have hD1 : ((r + 1 : ℕ) : ℝ) • (((symplecticForm n).wedgePow r).wedge α) = 0 := by
            have := congrArg (AltAlgebra.of M) hD0'
            rw [AltAlgebra.of_domDomCongr, map_zero] at this
            exact AltAlgebra.of_injective (2 * r + 1) (by rw [this, map_zero])
          rw [show n - 1 = r by omega, of_two_pow_eq, AltAlgebra.of_mul_of,
            (smul_eq_zero.1 hD1).resolve_left (by positivity), map_zero])
        exact AltAlgebra.of_injective 1 (by rw [hη_dec, hα0, hβ0, hγ0]; simp [comp_zero])
      | succ m =>
        obtain ⟨β₀, δ₀, hβ₀y, hδ₀y, hdec3, hpres2⟩ := decomp_one (sympDy_ey n) ψ
        obtain ⟨hβ₀x, hδ₀x⟩ := hpres2 (sympEx n) hψx (sympDy_ex n)
        let α := ρ₀.compContinuousLinearMap (sympIncl n)
        let β := β₀.compContinuousLinearMap (sympIncl n)
        let γ := γ₀.compContinuousLinearMap (sympIncl n)
        let δ := δ₀.compContinuousLinearMap (sympIncl n)
        have hη_dec : AltAlgebra.of (m + 2) η =
            AltAlgebra.of (m + 2) (α.compContinuousLinearMap (sympProj n)) +
            dx * AltAlgebra.of (m + 1) (β.compContinuousLinearMap (sympProj n)) +
            dy * AltAlgebra.of (m + 1) (γ.compContinuousLinearMap (sympProj n)) +
            (dx * dy) * AltAlgebra.of m (δ.compContinuousLinearMap (sympProj n)) := by
          rw [hdec1, hdec2, hdec3, eq_pullback_of_vanishesAt_ex_ey hρ₀x hρ₀y,
            eq_pullback_of_vanishesAt_ex_ey hβ₀x hβ₀y, eq_pullback_of_vanishesAt_ex_ey hγ₀x hγ₀y,
            eq_pullback_of_vanishesAt_ex_ey hδ₀x hδ₀y]
          dsimp only [dx, dy]
          rw [mul_add (AltAlgebra.of 1 (sympDx n)),
            ← mul_assoc (AltAlgebra.of 1 (sympDx n)) (AltAlgebra.of 1 (sympDy n))]
          abel
        have hmul := mul_decomp_four
          (a := AltAlgebra.of (m + 2) (α.compContinuousLinearMap (sympProj n)))
          (b := AltAlgebra.of (m + 1) (β.compContinuousLinearMap (sympProj n)))
          (c := AltAlgebra.of (m + 1) (γ.compContinuousLinearMap (sympProj n)))
          (d := AltAlgebra.of m (δ.compContinuousLinearMap (sympProj n))) (r := r)
          hAdx hAdy hdx2 hdy2 hxy
        rw [hη_dec, hmul, pullback_pow_mul_of, pullback_pow_mul_of, pullback_pow_mul_of,
          pullback_pow_mul_of, pullback_pow_mul_of, ← map_smul, ← comp_smul] at h
        let M := 2 * r + m + 2
        let A' := (((symplecticForm n).wedgePow (r + 1)).wedge α).domDomCongr
          (finCongr (show 2 * (r + 1) + (m + 2) = M + 2 by omega))
        let B' := (((symplecticForm n).wedgePow (r + 1)).wedge β).domDomCongr
          (finCongr (show 2 * (r + 1) + (m + 1) = M + 1 by omega))
        let C' := (((symplecticForm n).wedgePow (r + 1)).wedge γ).domDomCongr
          (finCongr (show 2 * (r + 1) + (m + 1) = M + 1 by omega))
        let D' := (((symplecticForm n).wedgePow (r + 1)).wedge δ).domDomCongr
            (finCongr (show 2 * (r + 1) + m = M by omega)) +
          (((r + 1 : ℕ) : ℝ) • (((symplecticForm n).wedgePow r).wedge α)).domDomCongr
            (finCongr (show 2 * r + (m + 2) = M by omega))
        have h4 : AltAlgebra.of (M + 2) (A'.compContinuousLinearMap (sympProj n)) +
            dx * AltAlgebra.of (M + 1) (B'.compContinuousLinearMap (sympProj n)) +
            dy * AltAlgebra.of (M + 1) (C'.compContinuousLinearMap (sympProj n)) +
            (dx * dy) * AltAlgebra.of M (D'.compContinuousLinearMap (sympProj n)) = 0 := by
          have hcD : D'.compContinuousLinearMap (sympProj n) =
              ((((symplecticForm n).wedgePow (r + 1)).wedge δ).domDomCongr
                (finCongr (show 2 * (r + 1) + m = M by omega))).compContinuousLinearMap
                  (sympProj n) +
              ((((r + 1 : ℕ) : ℝ) • (((symplecticForm n).wedgePow r).wedge α)).domDomCongr
                (finCongr (show 2 * r + (m + 2) = M by omega))).compContinuousLinearMap
                  (sympProj n) := by ext v; rfl
          rw [hcD, map_add]; simp only [A', B', C', of_domDomCongr_comp]; exact h
        obtain ⟨hA0', hB0', hC0', hD0'⟩ := four_component_unique h4
        have hA_alg :
            AltAlgebra.of 2 (symplecticForm n) ^ (r + 1) * AltAlgebra.of (m + 2) α = 0 := by
          rw [of_two_pow_eq, AltAlgebra.of_mul_of]
          have := congrArg (AltAlgebra.of (M + 2)) hA0'
          rwa [AltAlgebra.of_domDomCongr, map_zero] at this
        have hβ0 : β = 0 := ih (m + 1) (by omega) β (by
          rw [show n - (m + 1) = r + 1 by omega, of_two_pow_eq, AltAlgebra.of_mul_of]
          have := congrArg (AltAlgebra.of (M + 1)) hB0'
          rwa [AltAlgebra.of_domDomCongr, map_zero] at this)
        have hγ0 : γ = 0 := ih (m + 1) (by omega) γ (by
          rw [show n - (m + 1) = r + 1 by omega, of_two_pow_eq, AltAlgebra.of_mul_of]
          have := congrArg (AltAlgebra.of (M + 1)) hC0'
          rwa [AltAlgebra.of_domDomCongr, map_zero] at this)
        have hD_alg : AltAlgebra.of 2 (symplecticForm n) ^ (r + 1) * AltAlgebra.of m δ +
            ((r + 1 : ℕ) : ℝ) •
              (AltAlgebra.of 2 (symplecticForm n) ^ r * AltAlgebra.of (m + 2) α) = 0 := by
          have := congrArg (AltAlgebra.of M) hD0'
          rw [map_add, AltAlgebra.of_domDomCongr, AltAlgebra.of_domDomCongr, map_smul, map_zero,
            ← AltAlgebra.of_mul_of, ← AltAlgebra.of_mul_of, ← of_two_pow_eq,
            ← of_two_pow_eq] at this
          exact this
        have hδ0 : δ = 0 := ih m (by omega) δ (by
          have hmul := congrArg (fun x ↦ AltAlgebra.of 2 (symplecticForm n) * x) hD_alg
          simp only [mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ', mul_zero] at hmul
          rw [hA_alg, smul_zero, add_zero] at hmul
          rw [show n - m = r + 2 by omega]; exact hmul)
        have hα0 : α = 0 := ih (m + 2) hk_le α (by
          rw [hδ0, map_zero, mul_zero, zero_add] at hD_alg
          rw [show n - (m + 2) = r by omega]
          exact (smul_eq_zero.1 hD_alg).resolve_left (by positivity))
        exact AltAlgebra.of_injective (m + 2) (by rw [hη_dec, hα0, hβ0, hγ0, hδ0]; simp [comp_zero])

private lemma finite_continuousAlternatingMap (d k : ℕ) :
    Module.Finite ℝ (EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) :=
  Module.Finite.equiv ((exteriorPower.continuousAlternatingMapLinearEquiv ℝ
    (EuclideanSpace ℝ (Fin d)) k ℝ).trans exteriorPower.alternatingMapLinearEquiv.symm).symm

private lemma finrank_continuousAlternatingMap (d k : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) = d.choose k := by
  let e := (exteriorPower.continuousAlternatingMapLinearEquiv ℝ
    (EuclideanSpace ℝ (Fin d)) k ℝ).trans exteriorPower.alternatingMapLinearEquiv.symm
  rw [e.finrank_eq, AlternatingMap.finrank_eq_choose, finrank_euclideanSpace_fin]

/-- Wedge multiplication by the standard symplectic 2-form `ω ∧ ·` on `ℝ^{2n}`. -/
def symplecticWedgeMap (n k : ℕ) :
    (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (k + 2)]→L[ℝ] ℝ) where
  toFun η := ((symplecticForm n).wedge η).domDomCongr (finCongr (by omega))
  map_add' η₁ η₂ := by
    rw [ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.domDomCongr_add]
  map_smul' c η := by
    simp [ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.domDomCongr_smul]

/-- Evaluation lemma for `symplecticWedgeMap`. -/
@[simp]
theorem symplecticWedgeMap_apply (n k : ℕ)
    (η : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin k]→L[ℝ] ℝ) :
    symplecticWedgeMap n k η =
      ((symplecticForm n).wedge η).domDomCongr (finCongr (by omega)) := by
  rfl

/-- Linear Hard Lefschetz isomorphism: for `n ≥ 1`, wedge multiplication by the standard symplectic
2-form `ω ∧ · : ⋀^{n-1}(ℝ^{2n})^* → ⋀^{n+1}(ℝ^{2n})^*` is bijective. -/
theorem symplecticWedge_bijective (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (symplecticWedgeMap n (n - 1)) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1)]→L[ℝ] ℝ) :=
    finite_continuousAlternatingMap (2 * n) (n - 1)
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1 + 2)]→L[ℝ] ℝ) :=
    finite_continuousAlternatingMap (2 * n) (n - 1 + 2)
  have hinj : Function.Injective (symplecticWedgeMap n (n - 1)) := by
    rw [injective_iff_map_eq_zero]
    intro η hη
    apply symplecticForm_pow_mul_injective n (n - 1) (Nat.sub_le n 1) η
    rw [show n - (n - 1) = 1 by omega, pow_one, AltAlgebra.of_mul_of,
      ← AltAlgebra.of_domDomCongr (show 2 + (n - 1) = n - 1 + 2 by omega),
      ← symplecticWedgeMap_apply, hη, map_zero]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1)]→L[ℝ] ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1 + 2)]→L[ℝ] ℝ) := by
    rw [finrank_continuousAlternatingMap, finrank_continuousAlternatingMap,
      ← Nat.choose_symm (show n - 1 ≤ 2 * n by omega)]
    congr 1; omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

/-- Continuous linear equivalence `ω ∧ · : ⋀^{n-1}(ℝ^{2n})^* ≃L[ℝ] ⋀^{n+1}(ℝ^{2n})^*` for `n ≥ 1`
induced by the Linear Hard Lefschetz theorem. -/
def symplecticWedgeEquiv (n : ℕ) (hn : 1 ≤ n) :
    (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1)]→L[ℝ] ℝ) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1)]→L[ℝ] ℝ) :=
    finite_continuousAlternatingMap (2 * n) (n - 1)
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) :=
    finite_continuousAlternatingMap (2 * n) (n + 1)
  let castEquiv : (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1 + 2)]→L[ℝ] ℝ) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) :=
    { toFun := fun φ ↦ φ.domDomCongr (finCongr (by omega))
      invFun := fun φ ↦ φ.domDomCongr (finCongr (by omega))
      left_inv := fun φ ↦ by
        dsimp only; rw [← ContinuousAlternatingMap.domDomCongr_trans]; ext v; rfl
      right_inv := fun φ ↦ by
        dsimp only; rw [← ContinuousAlternatingMap.domDomCongr_trans]; ext v; rfl
      map_add' := fun φ ψ ↦ ContinuousAlternatingMap.domDomCongr_add _ φ ψ
      map_smul' := fun c φ ↦ ContinuousAlternatingMap.domDomCongr_smul _ c φ }
  let e := (LinearEquiv.ofBijective (symplecticWedgeMap n (n - 1))
    (symplecticWedge_bijective n hn)).trans castEquiv
  exact
    { e with
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Evaluation lemma for `symplecticWedgeEquiv`. -/
@[simp]
theorem symplecticWedgeEquiv_apply (n : ℕ) (hn : 1 ≤ n)
    (η : EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin (n - 1)]→L[ℝ] ℝ) :
    symplecticWedgeEquiv n hn η =
      ((symplecticForm n).wedge η).domDomCongr (finCongr (by omega)) := by
  ext v
  simp [symplecticWedgeEquiv, symplecticWedgeMap_apply, Function.comp_assoc]
  rfl

end HardLefschetz

/-! ### Smooth Contact Form Decomposition (Lemma 2.5 / `T9`) -/

section ContactDecomposition

open scoped ContDiff

/-- A `k`-form on `ℝ^{2n+1}` is horizontal (contains no `dt` components) when it equals the
pullback along `π = heisProj n` of its restriction to `ℝ^{2n}` via `ι = heisIncl n`. -/
def IsHorizontalForm {n k : ℕ}
    (η : EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  η = (η.compContinuousLinearMap (heisIncl n)).compContinuousLinearMap (heisProj n)

/-- Definition unfolding lemma for `IsHorizontalForm`. -/
theorem isHorizontalForm_def {n k : ℕ}
    (η : EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    IsHorizontalForm η ↔
      η = (η.compContinuousLinearMap (heisIncl n)).compContinuousLinearMap (heisProj n) := by
  rfl

/-- A `k`-form on `ℝ^{2n+1}` is horizontal if and only if it vanishes whenever one of its inputs
is the vertical unit vector `∂_t = heisVertVec n`. -/
theorem isHorizontalForm_iff_vanish_vertVec {n k : ℕ}
    (η : EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    IsHorizontalForm η ↔
      ∀ (v : Fin k → EuclideanSpace ℝ (Fin (2 * n + 1))),
        (∃ i, v i = heisVertVec n) → η v = 0 := by
  constructor
  · intro hη; rw [hη]
    exact vanishesAt_compContinuousLinearMap (heisProj_heisVertVec n) _
  · intro hv; rw [isHorizontalForm_def]
    have h := eq_comp_of_vanishesAt hv ((heisIncl n).comp (heisProj n)) fun x ↦
      ⟨x (Fin.last (2 * n)), by simpa using heis_vec_decomp n x⟩
    ext v
    simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrArg (fun f : EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin k]→L[ℝ] ℝ ↦ f v) h

/-- For forms of positive degree `k + 1`, being horizontal is equivalent to having zero interior
product with the vertical unit vector `∂_t = heisVertVec n`. -/
theorem isHorizontalForm_iff_curryLeft_vertVec {n k : ℕ}
    (η : EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    IsHorizontalForm η ↔ η.curryLeft (heisVertVec n) = 0 := by
  rw [isHorizontalForm_iff_vanish_vertVec]
  exact vanishesAt_iff_curryLeft_eq_zero (heisVertVec n) η

private def domDomCongrCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} (h : a = b) : (E [⋀^Fin a]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin b]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ.domDomCongr (finCongr h)
      map_add' := fun φ ψ ↦ ContinuousAlternatingMap.domDomCongr_add _ φ ψ
      map_smul' := fun c φ ↦ ContinuousAlternatingMap.domDomCongr_smul _ c φ } 1 fun φ ↦ by
    rw [one_mul]
    refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg φ) fun v ↦ ?_
    change ‖φ (v ∘ Fin.cast h)‖ ≤ ‖φ‖ * ∏ i : Fin b, ‖v i‖
    exact (φ.le_opNorm _).trans_eq (congrArg (‖φ‖ * ·)
      (Fintype.prod_equiv (finCongr h) _ _ fun _ ↦ rfl))

private def compCLM {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (k : ℕ) (f : E' →L[ℝ] E) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E' [⋀^Fin k]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ.compContinuousLinearMap f
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl } (‖f‖ ^ k) fun φ ↦ by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    calc ‖φ.compContinuousLinearMap f v‖ = ‖φ (fun i ↦ f (v i))‖ := rfl
      _ ≤ ‖φ‖ * ∏ i : Fin k, ‖f (v i)‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * ∏ i : Fin k, (‖f‖ * ‖v i‖) := by gcongr with i; exact f.le_opNorm (v i)
      _ = ‖f‖ ^ k * ‖φ‖ * ∏ i : Fin k, ‖v i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Smooth contact form decomposition: for `n ≥ 1`, every smooth `(n+1)`-form `κ` on `ℝ^{2n+1}`
admits smooth horizontal forms `β` (degree `n`) and `δ` (degree `n - 1`) with
`κ = α ∧ β + dα ∧ δ`, vanishing pointwise wherever `κ` vanishes, and satisfying
`tsupport β ∪ tsupport δ = tsupport κ`. -/
theorem contactForm_decomposition {n : ℕ} (hn : 1 ≤ n)
    {κ : EuclideanSpace ℝ (Fin (2 * n + 1)) →
      EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hκ : ContDiff ℝ ∞ κ) :
    ∃ (β : EuclideanSpace ℝ (Fin (2 * n + 1)) →
        EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin n]→L[ℝ] ℝ)
      (δ : EuclideanSpace ℝ (Fin (2 * n + 1)) →
        EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin (n - 1)]→L[ℝ] ℝ),
      (ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ δ) ∧
      ((∀ p, IsHorizontalForm (β p)) ∧ (∀ p, IsHorizontalForm (δ p))) ∧
      (∀ p, κ p =
        ((contactForm n p).wedge (β p)).domDomCongr (finCongr (by omega)) +
        ((extDeriv (contactForm n) p).wedge (δ p)).domDomCongr (finCongr (by omega))) ∧
      (∀ p, κ p = 0 → β p = 0 ∧ δ p = 0) ∧
      tsupport β ∪ tsupport δ = tsupport κ := by
  let curryVert : (EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin n]→L[ℝ] ℝ) :=
    (ContinuousLinearMap.apply ℝ _ (heisVertVec n)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let β := fun p ↦ (κ p).curryLeft (heisVertVec n)
  let η := fun p ↦ κ p - ((contactForm n p).wedge (β p)).domDomCongr (finCongr (by omega))
  let δ₀ := fun p ↦ (1 / 4 : ℝ) •
    (symplecticWedgeEquiv n hn).symm ((η p).compContinuousLinearMap (heisIncl n))
  let δ := fun p ↦ (δ₀ p).compContinuousLinearMap (heisProj n)
  have hβ_smooth : ContDiff ℝ ∞ β := by
    rw [show β = fun p ↦ curryVert (κ p) by ext p v; rfl]
    exact curryVert.contDiff.comp hκ
  have hη_smooth : ContDiff ℝ ∞ η := by
    have hcast : (fun p ↦ ((contactForm n p).wedge (β p)).domDomCongr
        (finCongr (show 1 + n = n + 1 by omega))) =
        (domDomCongrCLM (show 1 + n = n + 1 by omega)) ∘
          (fun p ↦ (contactForm n p).wedge (β p)) := by ext p v; rfl
    exact hκ.sub (hcast ▸ (domDomCongrCLM (show 1 + n = n + 1 by omega)).contDiff.comp
      ((contDiff_contactForm n).wedge hβ_smooth))
  have hδ_smooth : ContDiff ℝ ∞ δ :=
    (compCLM (n - 1) (heisProj n)).contDiff.comp
      ((((symplecticWedgeEquiv n hn).symm.toContinuousLinearMap.contDiff).comp
        ((compCLM (n + 1) (heisIncl n)).contDiff.comp hη_smooth)).const_smul (1 / 4 : ℝ))
  have hβ_horiz : ∀ p, IsHorizontalForm (β p) := fun p ↦
    (isHorizontalForm_iff_vanish_vertVec _).2 (vanishesAt_curryLeft_self (heisVertVec n) (κ p))
  have hδ_horiz : ∀ p, IsHorizontalForm (δ p) := fun p ↦ by
    rw [isHorizontalForm_def]; ext v
    simp [δ, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      heisProj_heisIncl]
  have hη_horiz : ∀ p, IsHorizontalForm (η p) := fun p ↦ by
    rw [isHorizontalForm_iff_curryLeft_vertVec]
    have hsub : (η p).curryLeft (heisVertVec n) = (κ p).curryLeft (heisVertVec n) -
        (((contactForm n p).wedge (β p)).domDomCongr
          (finCongr (show 1 + n = n + 1 by omega))).curryLeft (heisVertVec n) := by
      ext v; simp [η, ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [hsub, curryLeft_wedge_one_domDomCongr (contactForm n p) (heisVertVec n)
      ((isHorizontalForm_iff_vanish_vertVec (β p)).1 (hβ_horiz p)),
      contactForm_apply_vertVec, one_smul]
    exact sub_self (β p)
  have hdecomp : ∀ p, κ p =
      ((contactForm n p).wedge (β p)).domDomCongr (finCongr (by omega)) +
      ((extDeriv (contactForm n) p).wedge (δ p)).domDomCongr (finCongr (by omega)) := fun p ↦ by
    have hdα_δ : ((extDeriv (contactForm n) p).wedge (δ p)).domDomCongr
        (finCongr (show 1 + 1 + (n - 1) = n + 1 by omega)) = η p := by
      rw [extDeriv_contactForm n p]
      have hw : (((4 : ℝ) • (symplecticForm n).compContinuousLinearMap (heisProj n)).wedge
          ((δ₀ p).compContinuousLinearMap (heisProj n))).domDomCongr
          (finCongr (show 2 + (n - 1) = n + 1 by omega)) =
          (4 : ℝ) • (((symplecticForm n).wedge (δ₀ p)).domDomCongr
            (finCongr (show 2 + (n - 1) = n + 1 by omega))).compContinuousLinearMap
              (heisProj n) := by
        rw [ContinuousAlternatingMap.wedge_smul_left,
          ContinuousAlternatingMap.wedge_compContinuousLinearMap,
          ContinuousAlternatingMap.domDomCongr_smul]
        congr 1
      rw [hw, ← symplecticWedgeEquiv_apply n hn (δ₀ p),
        show symplecticWedgeEquiv n hn (δ₀ p) =
          (1 / 4 : ℝ) • (η p).compContinuousLinearMap (heisIncl n) by simp [δ₀]]
      have h4 : (4 : ℝ) • ((1 / 4 : ℝ) •
          (η p).compContinuousLinearMap (heisIncl n)).compContinuousLinearMap (heisProj n) =
          ((η p).compContinuousLinearMap (heisIncl n)).compContinuousLinearMap (heisProj n) := by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]; ring
      rw [h4, ← (isHorizontalForm_def (η p)).1 (hη_horiz p)]
    rw [hdα_δ]; simp [η]
  have hvanish : ∀ p, κ p = 0 → β p = 0 ∧ δ p = 0 := fun p hp ↦ by
    have hβp : β p = 0 := by simp [β, hp]
    have hηp : η p = 0 := by
      simp [η, hp, hβp, ContinuousAlternatingMap.wedge_def,
        ContinuousAlternatingMap.pairedWedge_zero_right]
    have hδ₀p : δ₀ p = 0 := by simp [δ₀, hηp, comp_zero]
    exact ⟨hβp, by simp [δ, hδ₀p, comp_zero]⟩
  have hsupp : Function.support β ∪ Function.support δ = Function.support κ := by
    ext p; simp only [Set.mem_union, Function.mem_support, ne_eq]
    refine ⟨fun h hp ↦ ?_, fun hκne ↦ ?_⟩
    · obtain ⟨hβp, hδp⟩ := hvanish p hp; exact h.elim (fun h ↦ h hβp) (fun h ↦ h hδp)
    · by_contra h; push Not at h; obtain ⟨hβp, hδp⟩ := h
      apply hκne
      rw [hdecomp p, hβp, hδp, ContinuousAlternatingMap.wedge_def,
        ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_zero_right,
        ContinuousAlternatingMap.pairedWedge_zero_right]
      simp only [ContinuousAlternatingMap.domDomCongr_zero, add_zero]
  exact ⟨β, δ, ⟨hβ_smooth, hδ_smooth⟩, ⟨hβ_horiz, hδ_horiz⟩, hdecomp, hvanish,
    by rw [tsupport, tsupport, tsupport, ← closure_union, hsupp]⟩

end ContactDecomposition

end Papers.arxiv_2303_12960
