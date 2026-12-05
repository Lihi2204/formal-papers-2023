module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Faria Martins, Frank W Nijhoff, Daniel
   Riccombeni, "The Darboux-KP system as an integrable Chern-Simons multiform theory in infinite
   dimensional space", arXiv:2305.03182 (v1), https://arxiv.org/abs/2305.03182. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2305_03182.DarbouxChernSimons

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-! # Higher Darboux-KP Multiforms, Curvature Remarks, and Repaired Eq. (3.7)
Section 3 (Footnote 3, 5-form, curvature-power remarks, repaired Eq. (3.7)) and Section 1
index-distinctness errata of `arXiv:2305.03182v1` on `MiwaSpace ι` under standard Lean axioms. -/

public section
namespace Papers.arxiv_2305_03182
open ContinuousAlternatingMap
open scoped ContDiff

section PrivateInfrastructure
variable {ι : Type*}

private lemma compCLM_smul {k : ℕ} (f : MiwaSpace ι →L[ℝ] MiwaSpace ι) (c : ℝ)
    (φ : MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ) :
    (c • φ).compContinuousLinearMap f = c • φ.compContinuousLinearMap f :=
  (compContinuousLinearMapₗ f).map_smul c φ
private lemma compCLM_sum {α : Type*} {k : ℕ} (s : Finset α) (f : MiwaSpace ι →L[ℝ] MiwaSpace ι)
    (φ : α → MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ) :
    (∑ a ∈ s, φ a).compContinuousLinearMap f = ∑ a ∈ s, (φ a).compContinuousLinearMap f :=
  map_sum (compContinuousLinearMapₗ f) φ s
private lemma wedge_sum_left {α : Type*} {k l : ℕ} (s : Finset α)
    (φ : α → MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ) (ψ : MiwaSpace ι [⋀^Fin l]→L[ℝ] ℝ) :
    (∑ a ∈ s, φ a).wedge ψ = ∑ a ∈ s, (φ a).wedge ψ := by
  simp_rw [wedge_def]
  exact pairedWedge_sum_left _ (ContinuousLinearMap.mul ℝ ℝ).continuous₂ s φ ψ
private lemma wedge_sum_right {α : Type*} {k l : ℕ} (s : Finset α)
    (φ : MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ) (ψ : α → MiwaSpace ι [⋀^Fin l]→L[ℝ] ℝ) :
    φ.wedge (∑ a ∈ s, ψ a) = ∑ a ∈ s, φ.wedge (ψ a) := by
  simp_rw [wedge_def]
  exact pairedWedge_sum_right _ (ContinuousLinearMap.mul ℝ ℝ).continuous₂ s φ ψ
private noncomputable def rangeProj {m : ℕ} (e : Fin m ↪ ι) : MiwaSpace ι →L[ℝ] MiwaSpace ι :=
  ∑ r : Fin m, (miwaCoordCLM (e r)).smulRight (miwaBasisVec (e r))
private lemma rangeProj_apply {m : ℕ} (e : Fin m ↪ ι) (u : MiwaSpace ι) :
    rangeProj e u = ∑ r : Fin m, u (e r) • miwaBasisVec (e r) := by
  simp [rangeProj, ContinuousLinearMap.smulRight_apply]
private lemma rangeProj_apply_coord {m : ℕ} (e : Fin m ↪ ι) (u : MiwaSpace ι) (s : Fin m) :
    rangeProj e u (e s) = u (e s) := by
  classical
  rw [rangeProj_apply, ← Finsupp.applyAddHom_apply, _root_.map_sum, Finset.sum_eq_single s
    (fun _ _ hr ↦ by simp [miwaBasisVec_apply_of_ne (e.injective.ne hr)]) (by simp)]; simp
private lemma rangeProj_apply_of_not_mem [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    (u : MiwaSpace ι) {i : ι} (hi : i ∉ Finset.image e Finset.univ) : rangeProj e u i = 0 := by
  rw [rangeProj_apply, ← Finsupp.applyAddHom_apply, _root_.map_sum, Finset.sum_eq_zero]
  intro r _; simp [miwaBasisVec_apply_of_ne fun h ↦ hi (Finset.mem_image.mpr ⟨r, by simp, h⟩)]
private lemma rangeProj_support_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι) (u : MiwaSpace ι) :
    (rangeProj e u).support ⊆ Finset.image e Finset.univ := fun _ h ↦
  by_contra fun hi ↦ Finsupp.mem_support_iff.mp h (rangeProj_apply_of_not_mem e u hi)
private lemma eval_of_rangeProj [DecidableEq ι] {m k : ℕ} (e : Fin m ↪ ι)
    {φ : MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ} {v : Fin k → MiwaSpace ι}
    (hv : ∀ s, (v s).support ⊆ Finset.image e Finset.univ) :
    φ v = (φ.compContinuousLinearMap (rangeProj e)) v := by
  rw [compContinuousLinearMap_apply, show rangeProj e ∘ v = v from funext fun s ↦ by
    ext i; by_cases hi : i ∈ Finset.image e Finset.univ
    · rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact rangeProj_apply_coord e (v s) r
    · rw [Function.comp_apply, rangeProj_apply_of_not_mem e (v s) hi,
        Finsupp.notMem_support_iff.mp fun h ↦ hi (hv s h)]]
private lemma dXi_comp_rangeProj {m : ℕ} (e : Fin m ↪ ι) (c : Fin m) (x : MiwaSpace ι) :
    (dXi (e c) x).compContinuousLinearMap (rangeProj e) = dXi (e c) x := by
  ext v; simp [rangeProj_apply_coord]
private lemma wedge_dXiWedge (k l : ℕ) (idx : Fin k → ι) (jdx : Fin l → ι) (x : MiwaSpace ι) :
    (dXiWedge k idx x).wedge (dXiWedge l jdx x) = dXiWedge (k + l) (Fin.append idx jdx) x := by
  apply AltAlgebra.of_injective (k + l); rw [← AltAlgebra.of_mul_of]
  have hcast {a b : ℕ} (h : a = b) (u : Fin a → ι) :
      AltAlgebra.of a (dXiWedge a u x) = AltAlgebra.of b (dXiWedge b (u ∘ Fin.cast h.symm) x) :=
    by subst h; rfl
  induction k with
  | zero =>
    rw [dXiWedge_zero, ← AltAlgebra.one_eq_of_zero, one_mul, Fin.append_left_nil idx jdx rfl]
    exact hcast (Nat.zero_add l).symm _
  | succ k ih =>
    rw [dXiWedge_succ, AltAlgebra.of_domDomCongr (Nat.add_comm 1 k), ← AltAlgebra.of_mul_of,
      mul_assoc, ih, AltAlgebra.of_mul_of, ← AltAlgebra.of_domDomCongr (Nat.add_comm 1 (k + l)),
      show domDomCongr (finCongr (Nat.add_comm 1 (k + l))) ((dXi (idx 0) x).wedge
        (dXiWedge (k + l) (Fin.append (fun m ↦ idx m.succ) jdx) x)) = dXiWedge (k + l + 1)
          (Fin.cons (idx 0) (Fin.append (fun m ↦ idx m.succ) jdx)) x from by
        rw [dXiWedge_succ]; simp only [Fin.cons_zero, Fin.cons_succ],
      hcast (Nat.add_right_comm k 1 l).symm]
    congr 2; rw [← Fin.append_cons]
    exact congrArg (Fin.append · jdx) (funext (Fin.cases rfl fun _ ↦ rfl))
private lemma extDeriv_smul_dXi_comp_rangeProj {m : ℕ} (e : Fin m ↪ ι) {f : MiwaSpace ι → ℝ}
    {x : MiwaSpace ι} (hf : DifferentiableAt ℝ f x) (c : Fin m) :
    (extDeriv (fun y ↦ f y • dXi (e c) y) x).compContinuousLinearMap (rangeProj e) =
      ∑ r : Fin m, partialXi (e r) f x • dXiWedge 2 ![e r, e c] x := by
  ext v
  have hp (i : Fin 2) : fderiv ℝ (fun y ↦ (f y • dXi (e c) y) (i.removeNth (rangeProj e ∘ v))) x
      ((rangeProj e ∘ v) i) =
      v (if i = 0 then 1 else 0) (e c) * ∑ r : Fin m, v i (e r) * partialXi (e r) f x := by
    have hi : i.removeNth (rangeProj e ∘ v) 0 (e c) = v (if i = 0 then 1 else 0) (e c) := by
      fin_cases i <;> simp [Fin.removeNth_apply, Fin.succAbove, rangeProj_apply_coord]
    rw [show (fun y ↦ (f y • dXi (e c) y) (i.removeNth (rangeProj e ∘ v))) =
        v (if i = 0 then 1 else 0) (e c) • f from funext fun y ↦ by simp [hi, mul_comm],
      (hf.hasFDerivAt.const_smul _).fderiv, _root_.smul_apply, smul_eq_mul,
      Function.comp_apply, rangeProj_apply, _root_.map_sum]; simp [map_smul, partialXi_def]
  have hdw (r : Fin m) :
      dXiWedge 2 ![e r, e c] x v = v 0 (e r) * v 1 (e c) - v 1 (e r) * v 0 (e c) := by
    rw [dXiWedge_apply, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1}
      from by decide, Finset.sum_pair (by decide)]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Fin.prod_univ_two]; ring
  rw [compContinuousLinearMap_apply, extDeriv_apply (hf.fun_smul ((show dXi (e c) = fun _ ↦
      dXi (e c) 0 from funext fun _ ↦ by ext w; simp).symm ▸ differentiableAt_const _))
      (rangeProj e ∘ v), Fin.sum_univ_two, ContinuousAlternatingMap.sum_apply, hp 0, hp 1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 from by decide, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hdw r]; ring
private lemma darbouxResidual_add_smul {B η : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) (hη : IsUniformlySmoothField η)
    (t : ℝ) (u w z : ι) (x : MiwaSpace ι) :
    darbouxResidual (fun i j y ↦ B i j y + t * η i j y) u w z x =
      darbouxResidual B u w z x + t * (partialXi u (η w z) x - B w u x * η u z x -
        η w u x * B u z x - t * (η w u x * η u z x)) := by
  rw [darbouxResidual_def, darbouxResidual_def,
    partialXi_add ((hB.contDiff w z).differentiable (by simp)).differentiableAt
      (((hη.contDiff w z).differentiable (by simp)).differentiableAt.const_mul t),
    partialXi_smul ((hη.contDiff w z).differentiable (by simp)).differentiableAt t]; ring
private lemma res_zero_of_inj {k : ℕ} {B : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B)
    {idx : Fin k → ι} (hinj : Function.Injective idx) (x : MiwaSpace ι) {a b c : Fin k}
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide) (hac : a ≠ c := by decide) :
    darbouxResidual B (idx c) (idx a) (idx b) x = 0 :=
  hSol.darbouxResidual_eq_zero x (hinj.ne hab) (hinj.ne hbc) (hinj.ne hac)
private lemma fin_inj_comp {k m : ℕ} {e : Fin m ↪ ℤ} {α : Fin k → Fin m} {β : Fin k → ℤ}
    (hβ : β = fun s ↦ e (α s)) (h : Function.Injective β) : Function.Injective α :=
  fun _ _ hab ↦ h (by rw [hβ]; exact congrArg e hab)
private lemma perm_fin5_reindex (c : ℝ) (π : Equiv.Perm (Fin 5))
    (g₁ g₂ : Equiv.Perm (Fin 5) → ℝ) (hg : ∀ σ, g₁ (σ * π) = g₂ σ) :
    (∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℝ) * (c * g₁ τ)) =
      c * (Equiv.Perm.sign π : ℝ) *
        ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * g₂ σ := by
  rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  exact (Fintype.sum_bijective (· * π) (Group.mulRight_bijective π) _ _ fun σ ↦ by
    rw [hg σ, map_mul, Units.val_mul, Int.cast_mul]; ring).symm
end PrivateInfrastructure

section Footnote3Completion
variable {ι : Type*}

/-- Footnote 3 (Section 3): basis curvature vanishing on `altRestrictedConn` iff Darboux-KP. -/
theorem altRestrictedConn_curvature_eq_zero_iff {m : ℕ} (e : Fin m ↪ ι)
    {C : ι → ι → MiwaSpace ι → ℝ} (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (x : MiwaSpace ι) :
    (∀ a b r : Fin m, r ≠ a → r ≠ b → a ≠ b →
      curvatureForm (altRestrictedConn e C) a b x ![miwaBasisVec (e r), miwaBasisVec (e b)] = 0) ↔
      (∀ i j k : ι, i ∈ Set.range e → j ∈ Set.range e → k ∈ Set.range e →
        i ≠ j → j ≠ k → i ≠ k → darbouxResidual C k i j x = 0) := by
  have hd a b := ((hC (e a) (e b)).differentiable (by simp)).differentiableAt (x := x)
  constructor
  · rintro h i j k ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨r, rfl⟩ hij hjk hik
    simpa [curvatureForm_altRestrictedConn_basis e x a b (hd a b) ⟨r, rfl⟩ hjk.symm] using
      h a b r (fun h' ↦ hik (congrArg e h').symm) (fun h' ↦ hjk (congrArg e h').symm)
        (fun h' ↦ hij (congrArg e h'))
  · rintro h a b r hra hrb hab
    rw [curvatureForm_altRestrictedConn_basis e x a b (hd a b) ⟨r, rfl⟩ (e.injective.ne hrb),
      neg_eq_zero]
    exact h _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨r, rfl⟩ (e.injective.ne hab) (e.injective.ne hrb.symm)
      (e.injective.ne hra.symm)

/-- Footnote 3 (Section 3): `CS_3(altRestrictedConn e C) = -\mathsf{L}^{(3)}` on `range e`. -/
theorem chernSimonsForm_one_altRestrictedConn_eq_of_subset [DecidableEq ι] {m : ℕ}
    (e : Fin m ↪ ι) (C : ι → ι → MiwaSpace ι → ℝ) (hC : IsUniformlySmoothField C)
    (x : MiwaSpace ι) (v : Fin 3 → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    chernSimonsForm 1 (altRestrictedConn e C) x v = -darbouxCS3Form C hC x v := by
  have hd a b := ((hC.contDiff (e a) (e b)).differentiable (by simp)).differentiableAt (x := x)
  have htr (M : MatrixDiffForm (MiwaSpace ι) m 1) (N : MatrixDiffForm (MiwaSpace ι) m 2) :
      trForm (wedgeMat M N) x v = ∑ a : Fin m, ∑ b : Fin m,
        (((M a b x).compContinuousLinearMap (rangeProj e)).wedge
          ((N b a x).compContinuousLinearMap (rangeProj e))) v := by
    rw [eval_of_rangeProj e hv]; simp only [compContinuousLinearMap_apply, trForm_apply,
      wedgeMat_apply, ContinuousAlternatingMap.sum_apply, wedge_compContinuousLinearMap]
  have hquad : trForm (wedgeMat (altRestrictedConn e C) (dMat (altRestrictedConn e C))) x v =
      -trForm (wedgeMat (restrictedConn e C) (dMat (restrictedConn e C))) x v := by
    rw [htr, htr]; simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [dMat_apply, dMat_apply, altRestrictedConn_apply, restrictedConn_apply,
      altRestrictedConn_def, restrictedConn_def, compCLM_smul, compCLM_smul, dXi_comp_rangeProj,
      dXi_comp_rangeProj, extDeriv_smul_dXi_comp_rangeProj e (hd b a).fun_neg a,
      extDeriv_smul_dXi_comp_rangeProj e (hd b a) b]
    simp only [partialXi_neg, wedge_smul_left, wedge_sum_right, wedge_smul_right,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib, dXiWedge_two, ← dXiWedge_three]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show ![e b, e r, e a] = ![e a, e r, e b] ∘ Equiv.swap (0 : Fin 3) 2 from
        funext fun i ↦ by fin_cases i <;> rfl,
      dXiWedge_comp_perm, Equiv.Perm.sign_swap (by decide)]; simp
  have hcub : trForm (wedgeMat (altRestrictedConn e C)
        (wedgeMat (altRestrictedConn e C) (altRestrictedConn e C))) x v =
      -trForm (wedgeMat (restrictedConn e C)
        (wedgeMat (restrictedConn e C) (restrictedConn e C))) x v := by
    rw [htr, htr]; simp_rw [wedgeMat_apply, compCLM_sum, wedge_sum_right,
      ContinuousAlternatingMap.sum_apply, ← wedge_compContinuousLinearMap, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [altRestrictedConn_apply, restrictedConn_apply, compCLM_smul, dXi_comp_rangeProj,
      wedge_smul_left, wedge_smul_right, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ← dXiWedge_three]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by decide
    rw [show ![e b, e c, e a] = ![e a, e b, e c] ∘ σ from funext fun i ↦ by
        fin_cases i <;> simp [hσ], dXiWedge_comp_perm, show Equiv.Perm.sign σ = 1 from by decide]
    simp
  rw [← chernSimonsForm_one_restrictedConn_eq_of_subset e C hC x v hv,
    chernSimonsForm_one, chernSimonsForm_one]
  simp only [Pi.add_apply, Pi.smul_apply, trForm_add, trForm_smul,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    hquad, hcub]; ring
end Footnote3Completion

section ExplicitFiveForm
variable {ι : Type*}

private noncomputable def kp5Integrand (B : ι → ι → MiwaSpace ι → ℝ) (idx : Fin 5 → ι)
    (x : MiwaSpace ι) : ℝ :=
  B (idx 0) (idx 2) x * partialXi (idx 1) (B (idx 2) (idx 4)) x *
      partialXi (idx 3) (B (idx 4) (idx 0)) x +
    (3 / 2 : ℝ) * (B (idx 0) (idx 1) x * B (idx 1) (idx 2) x * B (idx 2) (idx 4) x *
      partialXi (idx 3) (B (idx 4) (idx 0)) x) +
    (3 / 5 : ℝ) * (B (idx 0) (idx 1) x * B (idx 1) (idx 2) x * B (idx 2) (idx 3) x *
      B (idx 3) (idx 4) x * B (idx 4) (idx 0) x)

/-- Antisymmetrized component `\mathcal{L}^{(5)}_{jklmn}` (`\eqref{eq:hi-Lagr}`, Section 3). -/
noncomputable def darbouxKP5Comp (B : ι → ι → MiwaSpace ι → ℝ) (j k l m n : ι) (x : MiwaSpace ι) :
    ℝ :=
  (1 / 120 : ℝ) *
    ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * kp5Integrand B (![j, k, l, m, n] ∘ σ) x
theorem darbouxKP5Comp_def (B : ι → ι → MiwaSpace ι → ℝ) (j k l m n : ι) (x : MiwaSpace ι) :
    darbouxKP5Comp B j k l m n x =
      let idx : Fin 5 → ι := ![j, k, l, m, n]
      (1 / 120 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
        (B (idx (σ 0)) (idx (σ 2)) x * partialXi (idx (σ 1)) (B (idx (σ 2)) (idx (σ 4))) x *
            partialXi (idx (σ 3)) (B (idx (σ 4)) (idx (σ 0))) x +
          (3 / 2 : ℝ) * (B (idx (σ 0)) (idx (σ 1)) x * B (idx (σ 1)) (idx (σ 2)) x *
            B (idx (σ 2)) (idx (σ 4)) x * partialXi (idx (σ 3)) (B (idx (σ 4)) (idx (σ 0))) x) +
          (3 / 5 : ℝ) * (B (idx (σ 0)) (idx (σ 1)) x * B (idx (σ 1)) (idx (σ 2)) x *
            B (idx (σ 2)) (idx (σ 3)) x * B (idx (σ 3)) (idx (σ 4)) x *
            B (idx (σ 4)) (idx (σ 0)) x)) := by rfl

/-- Total `S_5`-antisymmetry of `darbouxKP5Comp`. -/
theorem darbouxKP5Comp_perm (B : ι → ι → MiwaSpace ι → ℝ) (σ : Equiv.Perm (Fin 5))
    (idx : Fin 5 → ι) (x : MiwaSpace ι) :
    darbouxKP5Comp B (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) (idx (σ 3)) (idx (σ 4)) x =
      (Equiv.Perm.sign σ : ℝ) * darbouxKP5Comp B (idx 0) (idx 1) (idx 2) (idx 3) (idx 4) x := by
  rw [darbouxKP5Comp, darbouxKP5Comp, show ![idx (σ 0), idx (σ 1), idx (σ 2), idx (σ 3),
      idx (σ 4)] = idx ∘ σ from funext fun i ↦ by fin_cases i <;> rfl,
    show ![idx 0, idx 1, idx 2, idx 3, idx 4] = idx from funext fun i ↦ by fin_cases i <;> rfl,
    mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  refine Fintype.sum_bijective (σ * ·) (Group.mulLeft_bijective σ) _ _ fun τ ↦ ?_
  rw [show (idx ∘ σ) ∘ τ = idx ∘ ⇑(σ * τ) from rfl, map_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Vanishing of `\mathcal{L}^{(5)}_{jklmn}` whenever any two indices coincide. -/
theorem darbouxKP5Comp_eq_zero_of_eq (B : ι → ι → MiwaSpace ι → ℝ) {j k l m n : ι}
    (h : j = k ∨ j = l ∨ j = m ∨ j = n ∨ k = l ∨ k = m ∨ k = n ∨ l = m ∨ l = n ∨ m = n)
    (x : MiwaSpace ι) : darbouxKP5Comp B j k l m n x = 0 := by
  have hs (a b : Fin 5) (heq : (![j, k, l, m, n] : Fin 5 → ι) a = ![j, k, l, m, n] b)
      (hab : a ≠ b := by decide) : darbouxKP5Comp B j k l m n x = 0 := by
    have hc := darbouxKP5Comp_perm B (Equiv.swap a b) ![j, k, l, m, n] x
    have hsw (i : Fin 5) : (![j, k, l, m, n] : Fin 5 → ι) (Equiv.swap a b i) =
        ![j, k, l, m, n] i := by simp [Equiv.swap_apply_def]; split_ifs <;> simp_all
    rw [hsw 0, hsw 1, hsw 2, hsw 3, hsw 4, Equiv.Perm.sign_swap hab] at hc; simp at hc; linarith
  rcases h with h | h | h | h | h | h | h | h | h | h
  exacts [hs 0 1 h, hs 0 2 h, hs 0 3 h, hs 0 4 h, hs 1 2 h, hs 1 3 h, hs 1 4 h,
    hs 2 3 h, hs 2 4 h, hs 3 4 h]

/-- Smooth `\ell^\infty` coefficient family for `\mathsf{L}^{(5)}` (`\eqref{eq:hi-Lagr}`). -/
noncomputable def darbouxKP5CompLp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : BoundedFamily (Fin 5 → ι) :=
  let b (σ : Equiv.Perm (Fin 5)) (a c : Fin 5) :=
    boundedFamilyPrecompCLM (fun idx : Fin 5 → ι ↦ (idx (σ a), idx (σ c))) (hB.lpLift x)
  let db (σ : Equiv.Perm (Fin 5)) (a u v : Fin 5) :=
    boundedFamilyPrecompCLM (fun idx : Fin 5 → ι ↦ (idx (σ a), idx (σ u), idx (σ v)))
      (hB.partialLpLift x)
  (1 / 120 : ℝ) • ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) •
    (b σ 0 2 * db σ 1 2 4 * db σ 3 4 0 +
      (3 / 2 : ℝ) • (b σ 0 1 * b σ 1 2 * b σ 2 4 * db σ 3 4 0) +
      (3 / 5 : ℝ) • (b σ 0 1 * b σ 1 2 * b σ 2 3 * b σ 3 4 * b σ 4 0))
@[simp] theorem darbouxKP5CompLp_apply (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (idx : Fin 5 → ι) :
    darbouxKP5CompLp B hB x idx = darbouxKP5Comp B (idx 0) (idx 1) (idx 2) (idx 3) (idx 4) x := by
  have hvec : (![idx 0, idx 1, idx 2, idx 3, idx 4] : Fin 5 → ι) = idx :=
    funext fun i ↦ by fin_cases i <;> rfl
  simp only [darbouxKP5CompLp, darbouxKP5Comp_def, hvec, lp.coeFn_smul, lp.coeFn_sum,
    lp.coeFn_add, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply, hB.lpLift_apply, hB.partialLpLift_apply]
theorem contDiff_darbouxKP5CompLp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ (darbouxKP5CompLp B hB) := by
  have hb (σ : Equiv.Perm (Fin 5)) (a c : Fin 5) :=
    (boundedFamilyPrecompCLM fun idx : Fin 5 → ι ↦ (idx (σ a), idx (σ c))).contDiff.comp
      hB.contDiff_lpLift
  have hdb (σ : Equiv.Perm (Fin 5)) (a u v : Fin 5) :=
    (boundedFamilyPrecompCLM fun idx : Fin 5 → ι ↦
      (idx (σ a), idx (σ u), idx (σ v))).contDiff.comp hB.contDiff_partialLpLift
  refine (ContDiff.sum fun σ _ ↦ ?_).const_smul (1 / 120 : ℝ)
  exact (((((hb σ 0 2).mul (hdb σ 1 2 4)).mul (hdb σ 3 4 0)).add
    (((((hb σ 0 1).mul (hb σ 1 2)).mul (hb σ 2 4)).mul (hdb σ 3 4 0)).const_smul (3 / 2 : ℝ))).add
    ((((((hb σ 0 1).mul (hb σ 1 2)).mul (hb σ 2 3)).mul (hb σ 3 4)).mul (hb σ 4 0)).const_smul
      (3 / 5 : ℝ))).const_smul (Equiv.Perm.sign σ : ℝ)

/-- Explicit Lagrangian `5`-form `\mathsf{L}^{(5)}` (`\eqref{eq:L5}`). -/
noncomputable def darbouxL5Form (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin 5]→L[ℝ] ℝ :=
  miwaSeriesCLM 5 (darbouxKP5CompLp B hB x)
theorem darbouxL5Form_def (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) : darbouxL5Form B hB x = miwaSeriesCLM 5 (darbouxKP5CompLp B hB x) := by rfl
theorem contDiff_darbouxL5Form (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    ContDiff ℝ ∞ (darbouxL5Form B hB) :=
  (miwaSeriesCLM 5).contDiff.comp (contDiff_darbouxKP5CompLp B hB)

/-- Identification of `\mathsf{L}^{(5)}` (`\eqref{eq:L5}`, `\eqref{eq:hi-Lagr}`) with
`darbouxCSForm 2 B hB`. -/
theorem darbouxL5Form_eq_darbouxCSForm_two (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : darbouxL5Form B hB = darbouxCSForm 2 B hB := by
  ext x : 1; rw [darbouxL5Form_def, darbouxCSForm_def, miwaSeriesCLM_eq_iff_antisymm_eq]; intro idx
  have hlhs : (∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℝ) * darbouxKP5CompLp B hB x
        (idx ∘ τ)) =
      ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * kp5Integrand B (idx ∘ σ) x := by
    have hτ (τ : Equiv.Perm (Fin 5)) : (Equiv.Perm.sign τ : ℝ) *
        darbouxKP5CompLp B hB x (idx ∘ τ) =
        darbouxKP5Comp B (idx 0) (idx 1) (idx 2) (idx 3) (idx 4) x := by
      simp only [darbouxKP5CompLp_apply, Function.comp_apply, darbouxKP5Comp_perm B τ idx x,
        ← mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    simp_rw [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [darbouxKP5Comp, show (![idx 0, idx 1, idx 2, idx 3, idx 4] : Fin 5 → ι) = idx from
      funext fun i ↦ by fin_cases i <;> rfl]; norm_num [Nat.factorial]; ring
  let bT (u v : Fin 5) (τ : Equiv.Perm (Fin 5)) := B (idx (τ u)) (idx (τ v)) x
  let dT (a u v : Fin 5) (τ : Equiv.Perm (Fin 5)) :=
    partialXi (idx (τ a)) (B (idx (τ u)) (idx (τ v))) x
  have hrhs (τ : Equiv.Perm (Fin 5)) : darbouxCSLp 2 B hB x (idx ∘ τ) =
      bT 0 2 τ * dT 1 2 4 τ * dT 3 4 0 τ +
        (-(3 / 4 : ℝ)) * (bT 0 2 τ * bT 2 1 τ * bT 1 4 τ * dT 3 4 0 τ) +
        (-(3 / 4 : ℝ)) * (bT 0 2 τ * dT 1 2 4 τ * bT 4 3 τ * bT 3 0 τ) +
        (3 / 5 : ℝ) * (bT 0 2 τ * bT 2 1 τ * bT 1 4 τ * bT 4 3 τ * bT 3 0 τ) := by
    have hc :
        (Finset.univ.filter fun r : Fin 2 ↦ (![false, false] : Fin 2 → Bool) r = true).card = 0 ∧
        (Finset.univ.filter fun r : Fin 2 ↦ (![true, false] : Fin 2 → Bool) r = true).card = 1 ∧
        (Finset.univ.filter fun r : Fin 2 ↦ (![false, true] : Fin 2 → Bool) r = true).card = 1 ∧
        (Finset.univ.filter fun r : Fin 2 ↦ (![true, true] : Fin 2 → Bool) r = true).card = 2 := by
      decide
    have hf : (⟨2 * (1 % (2 + 1)), by omega⟩ : Fin 5) = 2 := by decide
    rw [darbouxCSLp_apply, show (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![true, false], ![false, true], ![true, true]} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Bool.false_eq_true, Function.comp_apply, hf]
    norm_num [bT, dT]; ring
  let π₁ : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
  let π₃ : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * (Equiv.swap 0 2 * Equiv.swap 2 4)
  rw [hlhs]; simp_rw [hrhs, kp5Integrand, mul_add, Finset.sum_add_distrib]
  rw [perm_fin5_reindex (-(3 / 4 : ℝ)) (Equiv.swap 1 2)
      (fun τ ↦ bT 0 2 τ * bT 2 1 τ * bT 1 4 τ * dT 3 4 0 τ)
      (fun σ ↦ bT 0 1 σ * bT 1 2 σ * bT 2 4 σ * dT 3 4 0 σ) (fun σ ↦ by
        simp [bT, dT, Equiv.swap_apply_def]),
    perm_fin5_reindex (-(3 / 4 : ℝ)) π₃
      (fun τ ↦ bT 0 2 τ * dT 1 2 4 τ * bT 4 3 τ * bT 3 0 τ)
      (fun σ ↦ bT 0 1 σ * bT 1 2 σ * bT 2 4 σ * dT 3 4 0 σ) (fun σ ↦ by
        have hp : π₃ 0 = 2 ∧ π₃ 1 = 3 ∧ π₃ 2 = 4 ∧ π₃ 3 = 1 ∧ π₃ 4 = 0 := by decide
        simp only [bT, dT, Equiv.Perm.coe_mul, Function.comp_apply,
          hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]; ring),
    perm_fin5_reindex (3 / 5 : ℝ) π₁
      (fun τ ↦ bT 0 2 τ * bT 2 1 τ * bT 1 4 τ * bT 4 3 τ * bT 3 0 τ)
      (fun σ ↦ bT 0 1 σ * bT 1 2 σ * bT 2 3 σ * bT 3 4 σ * bT 4 0 σ) (fun σ ↦ by
        have hp : π₁ 0 = 0 ∧ π₁ 1 = 2 ∧ π₁ 2 = 1 ∧ π₁ 3 = 4 ∧ π₁ 4 = 3 := by decide
        simp only [bT, Equiv.Perm.coe_mul, Function.comp_apply,
          hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]),
    show Equiv.Perm.sign (Equiv.swap (1 : Fin 5) 2) = -1 from by decide,
    show Equiv.Perm.sign π₃ = -1 from by decide, show Equiv.Perm.sign π₁ = 1 from by decide]
  simp only [Function.comp_apply, bT, dT]; norm_num
  simp_rw [mul_left_comm (Equiv.Perm.sign _ : ℝ), ← Finset.mul_sum]; ring

/-- Finite-index quintuple coordinate wedge sum expansion `\eqref{eq:L5}` (Section 3). -/
theorem darbouxCSForm_two_eq_sum [Fintype ι] (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) :
    darbouxCSForm 2 B hB x = ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι, ∑ n : ι,
      darbouxKP5Comp B j k l m n x • dXiWedge 5 ![j, k, l, m, n] x := by
  rw [← darbouxL5Form_eq_darbouxCSForm_two, darbouxL5Form_def, miwaSeriesCLM_eq_sum_dXiWedge 5 _ x]
  let e5 : (ι × ι × ι × ι × ι) ≃ (Fin 5 → ι) :=
    ⟨fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      fun idx ↦ (idx 0, idx 1, idx 2, idx 3, idx 4), fun _ ↦ rfl,
      fun idx ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e5]; simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [e5, Equiv.coe_fn_mk]; rw [darbouxKP5CompLp_apply]; rfl

/-- Basis evaluation of `darbouxCSForm 2 B hB x` yields `120 * \mathcal{L}^{(5)}_{jklmn}(x)`. -/
theorem darbouxCSForm_two_basis (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) (j k l m n : ι) :
    darbouxCSForm 2 B hB x
        ![miwaBasisVec j, miwaBasisVec k, miwaBasisVec l, miwaBasisVec m, miwaBasisVec n] =
      120 * darbouxKP5Comp B j k l m n x := by
  rw [← darbouxL5Form_eq_darbouxCSForm_two, darbouxL5Form_def,
    show (![miwaBasisVec j, miwaBasisVec k, miwaBasisVec l, miwaBasisVec m, miwaBasisVec n] :
        Fin 5 → MiwaSpace ι) = fun r ↦ miwaBasisVec (![j, k, l, m, n] r) from
      funext fun r ↦ by fin_cases r <;> rfl,
    miwaSeriesCLM_basis_of_antisymm _ fun σ idx ↦ by
      simpa only [darbouxKP5CompLp_apply, Function.comp_apply] using darbouxKP5Comp_perm B σ idx x]
  norm_num [Nat.factorial]

/-- Agreement of `CS_5(restrictedConn e B)` with `darbouxCSForm 2 B hB` on `range e`. -/
theorem chernSimonsForm_two_restrictedConn_eq_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (x : MiwaSpace ι)
    (v : Fin 5 → MiwaSpace ι) (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    chernSimonsForm 2 (restrictedConn e B) x v = darbouxCSForm 2 B hB x v :=
  (darbouxCSForm_eq_chernSimonsForm_of_subset e 2 B hB x v hv).symm

/-- Exterior derivative identity `\mathrm{d}\mathsf{L}^{(5)} =
\mathrm{Tr}(\boldsymbol{F}_B^{\wedge 3})` (Section 3). -/
theorem extDeriv_darbouxCSForm_two (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    extDeriv (darbouxCSForm 2 B hB) = darbouxTrCurvPowForm 3 B hB :=
  extDeriv_darbouxCSForm 2 B hB
end ExplicitFiveForm

section CurvaturePowerRemarks
variable {ι : Type*}

private lemma curvatureForm_restrictedConn_comp_rangeProj {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hB : ∀ i j, ContDiff ℝ ∞ (B i j)) (x : MiwaSpace ι)
    (a b : Fin m) :
    (curvatureForm (restrictedConn e B) a b x).compContinuousLinearMap (rangeProj e) =
      ∑ j : Fin m, darbouxResidual B (e j) (e a) (e b) x • dXiWedge 2 ![e j, e a] x := by
  have hd := ((hB (e a) (e b)).differentiable (by simp)).differentiableAt (x := x)
  rw [curvatureForm_apply, ← compContinuousLinearMapₗ_apply, map_add,
    compContinuousLinearMapₗ_apply, compContinuousLinearMapₗ_apply, restrictedConn_def,
    extDeriv_smul_dXi_comp_rangeProj e hd a, compCLM_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← wedge_compContinuousLinearMap, compCLM_smul, compCLM_smul, dXi_comp_rangeProj,
    dXi_comp_rangeProj, wedge_smul_left, wedge_smul_right, smul_smul, ← dXiWedge_two,
    show ![e a, e j] = ![e j, e a] ∘ Equiv.swap (0 : Fin 2) 1 from funext fun i ↦ by
      fin_cases i <;> rfl, dXiWedge_comp_perm, Equiv.Perm.sign_swap (by decide)]
  simp [darbouxResidual_def, sub_eq_add_neg, neg_smul, add_smul]

private lemma wedgePowMat_two_restrictedConn_comp_rangeProj {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hB : ∀ i j, ContDiff ℝ ∞ (B i j)) (x : MiwaSpace ι)
    (a b : Fin m) :
    (wedgePowMat (curvatureForm (restrictedConn e B)) 2 a b x).compContinuousLinearMap
        (rangeProj e) = ∑ r : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      (darbouxResidual B (e j) (e a) (e r) x * darbouxResidual B (e l) (e r) (e b) x) •
        dXiWedge 4 ![e j, e a, e l, e r] x := by
  rw [wedgePowMat_succ, wedgePowMat_one, wedgeMat_apply, compCLM_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← wedge_compContinuousLinearMap, curvatureForm_restrictedConn_comp_rangeProj e hB x a r,
    curvatureForm_restrictedConn_comp_rangeProj e hB x r b]
  simp_rw [wedge_sum_left, wedge_sum_right, wedge_smul_left, wedge_smul_right, smul_smul,
    wedge_dXiWedge]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg (fun idx ↦ _ • dXiWedge 4 idx x) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Remark (Section 3): `\boldsymbol{F}_B^{\wedge 2}` vanishes on `range e` for Darboux-KP. -/
theorem wedgePowMat_two_restrictedConn_eq_zero_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B) (a b : Fin m)
    (x : MiwaSpace ι) (v : Fin 4 → MiwaSpace ι)
    (hv : ∀ s, (v s).support ⊆ Finset.image e Finset.univ) :
    wedgePowMat (curvatureForm (restrictedConn e B)) 2 a b x v = 0 := by
  rw [eval_of_rangeProj e hv,
    wedgePowMat_two_restrictedConn_comp_rangeProj e hSol.contDiff x a b]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hinj : Function.Injective ![e j, e a, e l, e r]
  · have h := res_zero_of_inj hSol hinj x (a := 1) (b := 3) (c := 0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; rw [h]; simp
  · simp [dXiWedge_eq_zero_of_not_injective hinj x]

/-- Global vanishing of `\boldsymbol{F}_B^{\wedge 2}` on Darboux-KP for `e : Fin m ≃ ι`. -/
theorem wedgePowMat_two_restrictedConn_eq_zero_of_isDarbouxKPSolution {m : ℕ} (e : Fin m ≃ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B) :
    wedgePowMat (curvatureForm (restrictedConn e.toEmbedding B)) 2 = 0 := by
  classical
  ext a b x v
  exact wedgePowMat_two_restrictedConn_eq_zero_of_subset e.toEmbedding hSol a b x v
    fun _ i _ ↦ Finset.mem_image.mpr ⟨e.symm i, Finset.mem_univ _, by simp⟩

/-- Remark (Section 3): `\boldsymbol{F}_B^{\wedge 3}` vanishes on `range e` for Darboux-KP. -/
theorem wedgePowMat_three_restrictedConn_eq_zero_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B) (a b : Fin m)
    (x : MiwaSpace ι) (v : Fin 6 → MiwaSpace ι)
    (hv : ∀ s, (v s).support ⊆ Finset.image e Finset.univ) :
    wedgePowMat (curvatureForm (restrictedConn e B)) 3 a b x v = 0 := by
  rw [eval_of_rangeProj e hv, wedgePowMat_succ, wedgeMat_apply, compCLM_sum,
    ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← wedge_compContinuousLinearMap, show (wedgePowMat (curvatureForm (restrictedConn e B)) 2
      a s x).compContinuousLinearMap (rangeProj e) = 0 from by
    ext w; exact wedgePowMat_two_restrictedConn_eq_zero_of_subset e hSol a s x _
      fun r ↦ rangeProj_support_subset e (w r)]
  simp [ContinuousAlternatingMap.wedge_def]

/-- Global vanishing of `\boldsymbol{F}_B^{\wedge 3}` on Darboux-KP for `e : Fin m ≃ ι`. -/
theorem wedgePowMat_three_restrictedConn_eq_zero_of_isDarbouxKPSolution {m : ℕ} (e : Fin m ≃ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B) :
    wedgePowMat (curvatureForm (restrictedConn e.toEmbedding B)) 3 = 0 := by
  classical
  ext a b x v
  exact wedgePowMat_three_restrictedConn_eq_zero_of_subset e.toEmbedding hSol a b x v
    fun _ i _ ↦ Finset.mem_image.mpr ⟨e.symm i, Finset.mem_univ _, by simp⟩

/-- Off-diagonal perturbation witnessing non-double-zero of `\boldsymbol{F}_B^{\wedge 2}`. -/
noncomputable def sqPerturbField (i j : ℤ) (x : MiwaSpace ℤ) : ℝ :=
  if i = 1 ∧ j = 2 then Real.sin (x 0) else 0
theorem sqPerturbField_def (i j : ℤ) (x : MiwaSpace ℤ) :
    sqPerturbField i j x = if i = 1 ∧ j = 2 then Real.sin (x 0) else 0 := by rfl

/-- Double off-diagonal perturbation witnessing non-triple-zero of
`\boldsymbol{F}_B^{\wedge 3}`. -/
noncomputable def cubePerturbField (i j : ℤ) (x : MiwaSpace ℤ) : ℝ :=
  (if i = 1 ∧ j = 2 then Real.sin (x 0) else 0) +
    (if i = 2 ∧ j = 4 then Real.sin (x 3) else 0)
theorem cubePerturbField_def (i j : ℤ) (x : MiwaSpace ℤ) :
    cubePerturbField i j x = (if i = 1 ∧ j = 2 then Real.sin (x 0) else 0) +
      (if i = 2 ∧ j = 4 then Real.sin (x 3) else 0) := by rfl

private lemma isUniformlySmoothField_ite_sin (a b c : ℤ) :
    IsUniformlySmoothField (fun i j (x : MiwaSpace ℤ) ↦
      if i = a ∧ j = b then Real.sin (x c) else 0) := by
  rw [isUniformlySmoothField_iff]
  let s := lp.singleContinuousLinearMap ℝ (fun _ : ℤ × ℤ ↦ ℝ) ⊤ (a, b)
  refine ⟨fun x ↦ s (Real.sin (miwaCoordCLM c x)),
    s.contDiff.comp (Real.contDiff_sin.comp (miwaCoordCLM c).contDiff), fun x i j ↦ ?_⟩
  simp only [s, lp.singleContinuousLinearMap_apply, lp.single_apply, miwaCoordCLM_apply]
  split_ifs <;> simp_all [Prod.ext_iff]
private lemma partialXi_ite_sin_zero (P : Prop) [Decidable P] (c k : ℤ) :
    partialXi k (fun y : MiwaSpace ℤ ↦ if P then Real.sin (y c) else 0) 0 =
      if P ∧ k = c then 1 else 0 := by
  by_cases hP : P
  · have hd := (Real.hasDerivAt_sin (miwaCoordCLM c 0)).comp_hasFDerivAt 0
      (miwaCoordCLM c).hasFDerivAt
    rw [show (fun y : MiwaSpace ℤ ↦ if P then Real.sin (y c) else 0) =
      Real.sin ∘ miwaCoordCLM c from funext fun y ↦ by simp [hP, miwaCoordCLM_apply],
      partialXi_def, hd.fderiv, _root_.smul_apply, smul_eq_mul, miwaCoordCLM_miwaBasisVec,
      miwaCoordCLM_apply, Finsupp.coe_zero, Pi.zero_apply, Real.cos_zero, one_mul]
    simp [hP, eq_comm]
  · simp [hP]
private lemma partialXi_expDarbouxField_self (i k : ℤ) (x : MiwaSpace ℤ) :
    partialXi k (expDarbouxField i i) x = if k = i then Real.exp (x i) else 0 := by
  have hd : HasFDerivAt (expDarbouxField i i)
      (Real.exp (miwaCoordCLM i x) • miwaCoordCLM i) x := by
    rw [show expDarbouxField i i = fun y ↦ Real.exp (miwaCoordCLM i y) from
      funext fun y ↦ by simp [expDarbouxField_def]]
    exact (Real.hasDerivAt_exp (miwaCoordCLM i x)).comp_hasFDerivAt x (miwaCoordCLM i).hasFDerivAt
  rw [partialXi_def, hd.fderiv, _root_.smul_apply, smul_eq_mul, miwaCoordCLM_apply,
    miwaCoordCLM_miwaBasisVec]; by_cases hki : k = i <;> [simp [hki]; simp [hki, Ne.symm hki]]
private lemma expDarbouxField_zero (i j : ℤ) :
    expDarbouxField i j 0 = if i = j then 1 else ((i : ℝ) - (j : ℝ))⁻¹ := by
  simp [expDarbouxField_def, expDarbouxLinear_apply]
private lemma darbouxResidual_expDarbouxField_step (k : ℤ) :
    darbouxResidual expDarbouxField (k + 1) k (k + 1) 0 = 2 := by
  rw [darbouxResidual_def, partialXi_expDarbouxField_of_ne (by omega) (k + 1) 0]
  simp [expDarbouxField_zero, expDarbouxWeight_def, show k ≠ k + 1 from by omega,
    show k + 1 ≠ k from by omega]; norm_num
private lemma darbouxResidual_exp_pert_zero {η : ℤ → ℤ → MiwaSpace ℤ → ℝ}
    (hη : IsUniformlySmoothField η) (h0 : ∀ i j, η i j 0 = 0) (t : ℝ) (u w z : ℤ) :
    darbouxResidual (fun i j y ↦ expDarbouxField i j y + t * η i j y) u w z 0 =
      darbouxResidual expDarbouxField u w z 0 + t * partialXi u (η w z) 0 := by
  rw [darbouxResidual_add_smul isUniformlySmoothField_expDarbouxField hη, h0, h0]; ring
private lemma res_exp_pert_zero_of_px {k : ℕ} {η : ℤ → ℤ → MiwaSpace ℤ → ℝ}
    (hη : IsUniformlySmoothField η) (h0 : ∀ i j, η i j 0 = 0) {idx : Fin k → ℤ}
    (hinj : Function.Injective idx) (a b c : Fin k) (t : ℝ)
    (hpx : partialXi (idx c) (η (idx a) (idx b)) 0 = 0)
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide) (hac : a ≠ c := by decide) :
    darbouxResidual (fun i j y ↦ expDarbouxField i j y + t * η i j y)
      (idx c) (idx a) (idx b) 0 = 0 := by
  rw [darbouxResidual_exp_pert_zero hη h0,
    res_zero_of_inj isDarbouxKPSolution_expDarbouxField hinj 0 hab hbc hac, hpx]; ring
private lemma dXiWedge_perm_basis {k : ℕ} {e : Fin k ↪ ι} (π : Equiv.Perm (Fin k))
    (x : MiwaSpace ι) : dXiWedge k (e ∘ π) x (fun s ↦ miwaBasisVec (e s)) =
      (Equiv.Perm.sign π : ℝ) := by
  rw [dXiWedge_comp_perm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    dXiWedge_basis_self e.injective x, mul_one]

/-- Remark (Section 3): `\boldsymbol{F}_B^{\wedge 2}` does not necessarily have a double zero
on `IsDarbouxKPSolution B` (witnessed on `expDarbouxField` with derivative `-2 ≠ 0`). -/
theorem curvatureForm_sq_not_doubleZero_witness :
    let e : Fin 4 ↪ ℤ := ⟨fun r ↦ (r : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩
    IsUniformlySmoothField sqPerturbField ∧
      darbouxResidual expDarbouxField 3 2 3 0 = 2 ∧
      HasDerivAt (fun t : ℝ ↦ wedgePowMat (curvatureForm (restrictedConn e
        (fun i j y ↦ expDarbouxField i j y + t * sqPerturbField i j y))) 2 1 3 0
          ![miwaBasisVec 0, miwaBasisVec 1, miwaBasisVec 2, miwaBasisVec 3]) (-2) 0 ∧
      deriv (fun t : ℝ ↦ wedgePowMat (curvatureForm (restrictedConn e
        (fun i j y ↦ expDarbouxField i j y + t * sqPerturbField i j y))) 2 1 3 0
          ![miwaBasisVec 0, miwaBasisVec 1, miwaBasisVec 2, miwaBasisVec 3]) 0 ≠ 0 := by
  let e : Fin 4 ↪ ℤ := ⟨fun r ↦ (r : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩
  let v : Fin 4 → MiwaSpace ℤ := fun s ↦ miwaBasisVec (e s)
  have hη : IsUniformlySmoothField sqPerturbField := isUniformlySmoothField_ite_sin 1 2 0
  have h0 : ∀ i j, sqPerturbField i j 0 = 0 := fun _ _ ↦ by simp [sqPerturbField_def]
  have h323 : darbouxResidual expDarbouxField 3 2 3 0 = 2 := by
    simpa using darbouxResidual_expDarbouxField_step 2
  have hv0 : v = ![miwaBasisVec 0, miwaBasisVec 1, miwaBasisVec 2, miwaBasisVec 3] :=
    funext fun s ↦ by fin_cases s <;> rfl
  have hpx (w z u : ℤ) : partialXi u (sqPerturbField w z) 0 =
      if w = 1 ∧ z = 2 ∧ u = 0 then 1 else 0 := by
    rw [show sqPerturbField w z = fun y ↦ if w = 1 ∧ z = 2 then Real.sin (y 0) else 0 from
      funext (sqPerturbField_def w z), partialXi_ite_sin_zero]; simp only [and_assoc]
  have hlin (t : ℝ) : wedgePowMat (curvatureForm (restrictedConn e
      (fun i j y ↦ expDarbouxField i j y + t * sqPerturbField i j y))) 2 1 3 0 v = (-2) * t := by
    rw [eval_of_rangeProj e (by simp [v, support_miwaBasisVec, Finset.mem_image]),
      wedgePowMat_two_restrictedConn_comp_rangeProj e
        (isUniformlySmoothField_expDarbouxField.add (hη.smul t)).contDiff 0 1 3]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hterm (r j l : Fin 4) : (darbouxResidual (fun i j y ↦ expDarbouxField i j y +
          t * sqPerturbField i j y) (e j) (e 1) (e r) 0 * darbouxResidual (fun i j y ↦
          expDarbouxField i j y + t * sqPerturbField i j y) (e l) (e r) (e 3) 0) *
          dXiWedge 4 ![e j, e 1, e l, e r] 0 v =
        if r = 2 ∧ j = 0 ∧ l = 3 then (-2) * t else 0 := by
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl⟩
        rw [show dXiWedge 4 ![e 0, e 1, e 3, e 2] 0 v = -1 from by
            rw [show (![e 0, e 1, e 3, e 2] : Fin 4 → ℤ) = e ∘ ⇑(Equiv.swap (2 : Fin 4) 3) from
                funext fun s ↦ by fin_cases s <;> exact congrArg e (by decide),
              dXiWedge_perm_basis, Equiv.Perm.sign_swap (by decide)]; norm_num,
          darbouxResidual_exp_pert_zero hη h0, darbouxResidual_exp_pert_zero hη h0,
          res_zero_of_inj isDarbouxKPSolution_expDarbouxField e.injective 0 (a := 1) (b := 2)
            (c := 0)]
        simp only [hpx, show e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2 ∧ e 3 = 3 from ⟨rfl, rfl, rfl, rfl⟩,
          h323]; norm_num; ring
      · by_cases hinj : Function.Injective ![e j, e 1, e l, e r]
        · by_cases hrj : r = 2 ∧ j = 0
          · rcases hrj with ⟨rfl, rfl⟩
            exact absurd ⟨rfl, rfl, (by decide : ∀ l : Fin 4, Function.Injective ![0, 1, l, 2] →
              l = 3) l (fin_inj_comp (funext fun s ↦ by fin_cases s <;> rfl) hinj)⟩ h
          · refine mul_eq_zero_of_left (mul_eq_zero_of_left (res_exp_pert_zero_of_px hη h0 hinj 1 3
              0 t ?_) _) _
            simp [Matrix.cons_val, hpx, show e 1 = 1 from rfl,
              show ¬(e r = 2 ∧ e j = 0) from fun ⟨a, b⟩ ↦ hrj ⟨e.injective a, e.injective b⟩]
        · simp [dXiWedge_eq_zero_of_not_injective hinj 0]
    rw [Fintype.sum_eq_single 2 (fun _ h ↦ by simp [hterm, h]),
      Fintype.sum_eq_single 0 (fun _ h ↦ by simp [hterm, h]),
      Fintype.sum_eq_single 3 (fun _ h ↦ by simp [hterm, h]), hterm]; simp
  have hder : HasDerivAt (fun t : ℝ ↦ wedgePowMat (curvatureForm (restrictedConn e
      (fun i j y ↦ expDarbouxField i j y + t * sqPerturbField i j y))) 2 1 3 0 v) (-2) 0 := by
    simpa only [hlin, id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
  rw [hv0] at hder; exact ⟨hη, h323, hder, by rw [hder.deriv]; norm_num⟩

/-- Remark (Section 3): `\boldsymbol{F}_B^{\wedge 3}` does not necessarily have a triple zero
on `IsDarbouxKPSolution B` (witnessed on `expDarbouxField` with second derivative `4 ≠ 0`). -/
theorem curvatureForm_cube_not_tripleZero_witness :
    let e : Fin 6 ↪ ℤ := ⟨fun r ↦ (r : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩
    IsUniformlySmoothField cubePerturbField ∧
      darbouxResidual expDarbouxField 5 4 5 0 = 2 ∧
      HasDerivAt (deriv (fun t : ℝ ↦ wedgePowMat (curvatureForm (restrictedConn e
        (fun i j y ↦ expDarbouxField i j y + t * cubePerturbField i j y))) 3 1 5 0
          ![miwaBasisVec 0, miwaBasisVec 1, miwaBasisVec 2, miwaBasisVec 3,
            miwaBasisVec 4, miwaBasisVec 5])) 4 0 ∧
      deriv (deriv (fun t : ℝ ↦ wedgePowMat (curvatureForm (restrictedConn e
        (fun i j y ↦ expDarbouxField i j y + t * cubePerturbField i j y))) 3 1 5 0
          ![miwaBasisVec 0, miwaBasisVec 1, miwaBasisVec 2, miwaBasisVec 3,
            miwaBasisVec 4, miwaBasisVec 5])) 0 ≠ 0 := by
  let e : Fin 6 ↪ ℤ := ⟨fun r ↦ (r : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩
  let v : Fin 6 → MiwaSpace ℤ := fun s ↦ miwaBasisVec (e s)
  have hη : IsUniformlySmoothField cubePerturbField :=
    (isUniformlySmoothField_ite_sin 1 2 0).add (isUniformlySmoothField_ite_sin 2 4 3)
  have h0 : ∀ i j, cubePerturbField i j 0 = 0 := fun _ _ ↦ by simp [cubePerturbField_def]
  have h545 : darbouxResidual expDarbouxField 5 4 5 0 = 2 := by
    simpa using darbouxResidual_expDarbouxField_step 4
  have hv0 : v = ![miwaBasisVec 0, miwaBasisVec 1, miwaBasisVec 2, miwaBasisVec 3,
      miwaBasisVec 4, miwaBasisVec 5] := funext fun s ↦ by fin_cases s <;> rfl
  have hpx (w z u : ℤ) : partialXi u (cubePerturbField w z) 0 =
      (if w = 1 ∧ z = 2 ∧ u = 0 then 1 else 0) + (if w = 2 ∧ z = 4 ∧ u = 3 then 1 else 0) := by
    have hd a b c := ((isUniformlySmoothField_ite_sin a b c).contDiff w z).differentiable
      (by simp) |>.differentiableAt (x := (0 : MiwaSpace ℤ))
    rw [show cubePerturbField w z = fun y ↦ (if w = 1 ∧ z = 2 then Real.sin (y 0) else 0) +
      if w = 2 ∧ z = 4 then Real.sin (y 3) else 0 from funext (cubePerturbField_def w z),
      partialXi_add (hd 1 2 0) (hd 2 4 3) u, partialXi_ite_sin_zero, partialXi_ite_sin_zero]
    simp only [and_assoc]
  have hquad (t : ℝ) : wedgePowMat (curvatureForm (restrictedConn e
      (fun i j y ↦ expDarbouxField i j y + t * cubePerturbField i j y))) 3 1 5 0 v = 2 * t ^ 2 := by
    have happ (j l r p s : Fin 6) : Fin.append ![e j, e 1, e l, e r] ![e p, e s] =
        ![e j, e 1, e l, e r, e p, e s] := funext fun i ↦ by fin_cases i <;> rfl
    rw [eval_of_rangeProj e (by simp [v, support_miwaBasisVec, Finset.mem_image]),
      wedgePowMat_succ, wedgeMat_apply, compCLM_sum]
    simp_rw [← wedge_compContinuousLinearMap, wedgePowMat_two_restrictedConn_comp_rangeProj e
        (isUniformlySmoothField_expDarbouxField.add (hη.smul t)).contDiff 0 1,
      curvatureForm_restrictedConn_comp_rangeProj e
        (isUniformlySmoothField_expDarbouxField.add (hη.smul t)).contDiff 0 _ 5,
      wedge_sum_left, wedge_sum_right, wedge_smul_left, wedge_smul_right, smul_smul,
      wedge_dXiWedge, happ, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    have hterm (s r j l p : Fin 6) : (darbouxResidual (fun i j y ↦ expDarbouxField i j y +
          t * cubePerturbField i j y) (e j) (e 1) (e r) 0 * darbouxResidual (fun i j y ↦
          expDarbouxField i j y + t * cubePerturbField i j y) (e l) (e r) (e s) 0 *
          darbouxResidual (fun i j y ↦ expDarbouxField i j y + t * cubePerturbField i j y)
          (e p) (e s) (e 5) 0) * dXiWedge 6 ![e j, e 1, e l, e r, e p, e s] 0 v =
        if s = 4 ∧ r = 2 ∧ j = 0 ∧ l = 3 ∧ p = 5 then 2 * t ^ 2 else 0 := by
      split_ifs with h
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        let π : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
        rw [show dXiWedge 6 ![e 0, e 1, e 3, e 2, e 5, e 4] 0 v = 1 from by
            rw [show (![e 0, e 1, e 3, e 2, e 5, e 4] : Fin 6 → ℤ) = e ∘ π from
                funext fun s ↦ by fin_cases s <;> exact congrArg e (by decide),
              dXiWedge_perm_basis, show Equiv.Perm.sign π = 1 from by decide]; simp,
          darbouxResidual_exp_pert_zero hη h0, darbouxResidual_exp_pert_zero hη h0,
          darbouxResidual_exp_pert_zero hη h0,
          res_zero_of_inj isDarbouxKPSolution_expDarbouxField e.injective 0 (a := 1) (b := 2)
            (c := 0),
          res_zero_of_inj isDarbouxKPSolution_expDarbouxField e.injective 0 (a := 2) (b := 4)
            (c := 3)]
        simp only [hpx, show e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2 ∧ e 3 = 3 ∧ e 4 = 4 ∧ e 5 = 5 from
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h545]; norm_num; ring
      · by_cases hinj : Function.Injective ![e j, e 1, e l, e r, e p, e s]
        · by_cases hrj : r = 2 ∧ j = 0
          · rcases hrj with ⟨rfl, rfl⟩
            by_cases hsl : s = 4 ∧ l = 3
            · rcases hsl with ⟨rfl, rfl⟩
              exact absurd ⟨rfl, rfl, rfl, rfl, (by decide : ∀ p : Fin 6,
                Function.Injective ![0, 1, 3, 2, p, 4] → p = 5) p
                (fin_inj_comp (funext fun i ↦ by fin_cases i <;> rfl) hinj)⟩ h
            · refine mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right _
                (res_exp_pert_zero_of_px hη h0 hinj 3 5 2 t ?_)) _) _
              simp [Matrix.cons_val, hpx, show e 2 = 2 from rfl, show (2 : ℤ) ≠ 1 from by decide,
                show ¬(e s = 4 ∧ e l = 3) from fun ⟨a, b⟩ ↦ hsl ⟨e.injective a, e.injective b⟩]
          · refine mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left
              (res_exp_pert_zero_of_px hη h0 hinj 1 3 0 t ?_) _) _) _
            simp [Matrix.cons_val, hpx, show e 1 = 1 from rfl, show (1 : ℤ) ≠ 2 from by decide,
              show ¬(e r = 2 ∧ e j = 0) from fun ⟨a, b⟩ ↦ hrj ⟨e.injective a, e.injective b⟩]
        · simp [dXiWedge_eq_zero_of_not_injective hinj 0]
    simp_rw [mul_assoc, Nat.reduceMul, Nat.reduceAdd]
    rw [Fintype.sum_eq_single 4 (fun _ h ↦ by simp_rw [← mul_assoc]; simp [hterm, h]),
      Fintype.sum_eq_single 2 (fun _ h ↦ by simp_rw [← mul_assoc]; simp [hterm, h]),
      Fintype.sum_eq_single 0 (fun _ h ↦ by simp_rw [← mul_assoc]; simp [hterm, h]),
      Fintype.sum_eq_single 3 (fun _ h ↦ by simp_rw [← mul_assoc]; simp [hterm, h]),
      Fintype.sum_eq_single 5 (fun _ h ↦ by simp_rw [← mul_assoc]; simp [hterm, h])]
    simp_rw [← mul_assoc]; rw [hterm]; simp
  have hderiv2 : HasDerivAt (deriv (fun t : ℝ ↦ wedgePowMat (curvatureForm (restrictedConn e
      (fun i j y ↦ expDarbouxField i j y + t * cubePerturbField i j y))) 3 1 5 0 v)) 4 0 := by
    rw [funext hquad, show deriv (fun t : ℝ ↦ 2 * t ^ 2) = fun t : ℝ ↦ 4 * t from funext fun t ↦
      by convert ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).deriv using 1; ring]
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
  rw [hv0] at hderiv2; exact ⟨hη, h545, hderiv2, by rw [hderiv2.deriv]; norm_num⟩
end CurvaturePowerRemarks

section RepairedEq37AndErrata
variable {ι : Type*}

/-- Repaired Eq. (3.7) (Section 3): cyclic expansion of
`\mathrm{Tr}(\boldsymbol{F}_B^{\wedge m})`. -/
theorem darbouxTrCurvPowForm_eq_sum_repaired [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) :
    darbouxTrCurvPowForm m B hB x = ∑ j : Fin m → ι, ∑ l : Fin m → ι,
      (∏ r : Fin m, darbouxResidual B (j r)
        (l ⟨(r.val + m - 1) % m, Nat.mod_lt _ hm⟩) (l r) x) •
        dXiWedge (2 * m) (fun k ↦ if k.val % 2 = 0 then j ⟨k.val / 2, by omega⟩
          else l ⟨(k.val / 2 + m - 1) % m, Nat.mod_lt _ hm⟩) x := by
  have hmod (r : Fin m) : ((2 * ((r.val + 1) % m) + 1) / 2 + m - 1) % m = r.val := by
    rw [show (2 * ((r.val + 1) % m) + 1) / 2 = (r.val + 1) % m by omega, Nat.add_sub_assoc hm,
      Nat.mod_add_mod, show r.val + 1 + (m - 1) = r.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt r.isLt]
  let eCyc : ((Fin m → ι) × (Fin m → ι)) ≃ (Fin (2 * m) → ι) :=
    ⟨fun p k ↦ if k.val % 2 = 0 then p.1 ⟨k.val / 2, by omega⟩
        else p.2 ⟨(k.val / 2 + m - 1) % m, Nat.mod_lt _ hm⟩,
      fun idx ↦ (fun r ↦ idx ⟨2 * r.val, by omega⟩, fun r ↦ idx ⟨2 * ((r.val + 1) % m) + 1,
        by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩),
      fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun r ↦ by simp [hmod r]),
      fun idx ↦ funext fun k ↦ by
        by_cases hk : k.val % 2 = 0
        · simp [hk, show 2 * (k.val / 2) = k.val by omega]
        · have hm2 : ((k.val / 2 + m - 1) % m + 1) % m = k.val / 2 := by
            rw [Nat.mod_add_mod, show k.val / 2 + m - 1 + 1 = k.val / 2 + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp [hk, hm2, show 2 * (k.val / 2) + 1 = k.val by omega]⟩
  rw [darbouxTrCurvPowForm_def, miwaSeriesCLM_eq_sum_dXiWedge (2 * m) _ x,
    ← Equiv.sum_comp eCyc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [eCyc, Equiv.coe_fn_mk]; rw [darbouxTrCurvPowLp_apply]; congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [show (2 * r.val) % 2 = 0 by omega, show (2 * r.val + 1) % 2 ≠ 0 by omega,
    show (2 * ((r.val + 1) % m) + 1) % 2 ≠ 0 by omega, ↓reduceIte,
    show 2 * r.val / 2 = r.val from by omega, show (2 * r.val + 1) / 2 = r.val from by omega]
  exact congrArg (darbouxResidual B (j r) (l ⟨(r.val + m - 1) % m, Nat.mod_lt _ hm⟩) · x)
    (congrArg l (Fin.ext (hmod r)))

/-- For `m ≥ 2`, every factor `r : Fin m` in `darbouxTrCurvPowLp m` has pairwise distinct
indices whenever `idx : Fin (2 * m) → ι` is injective. -/
theorem darbouxTrCurvPowLp_factor_distinct {m : ℕ} (hm : 2 ≤ m) {idx : Fin (2 * m) → ι}
    (hinj : Function.Injective idx) (r : Fin m) :
    idx ⟨2 * r.val, by omega⟩ ≠ idx ⟨2 * r.val + 1, by omega⟩ ∧
      idx ⟨2 * r.val + 1, by omega⟩ ≠ idx ⟨2 * ((r.val + 1) % m) + 1,
        by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩ ∧
      idx ⟨2 * r.val, by omega⟩ ≠ idx ⟨2 * ((r.val + 1) % m) + 1,
        by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩ := by
  have hmod : (r.val + 1) % m ≠ r.val := by
    by_cases hr : r.val + 1 < m <;> [rw [Nat.mod_eq_of_lt hr];
      rw [show r.val + 1 = m by omega, Nat.mod_self]] <;> omega
  exact ⟨hinj.ne (Fin.ne_of_val_ne (by simp)), hinj.ne (Fin.ne_of_val_ne fun h ↦
    hmod (by simp at h; omega)), hinj.ne (Fin.ne_of_val_ne (by simp; omega))⟩

private lemma miwaSeriesCLM_eq_of_injective {k : ℕ} (u₁ u₂ : BoundedFamily (Fin k → ι))
    (hu : ∀ idx : Fin k → ι, Function.Injective idx → u₁ idx = u₂ idx) :
    miwaSeriesCLM k u₁ = miwaSeriesCLM k u₂ := by
  classical
  ext v
  have hsub r : (v r).support ⊆ Finset.univ.biUnion fun a : Fin k ↦ (v a).support :=
    Finset.subset_biUnion_of_mem (fun a ↦ (v a).support) (Finset.mem_univ r)
  rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset u₁ 0 v _ hsub,
    miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset u₂ 0 v _ hsub]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hinj : Function.Injective idx
  · rw [hu idx hinj]
  · simp [dXiWedge_eq_zero_of_not_injective hinj 0]

/-- `(n + 1)`-fold zero factorization (Section 3) for `extDeriv (darbouxCSForm n (B + t • η)) x`. -/
theorem extDeriv_darbouxCSForm_perturbation_pow {n : ℕ} (hn : 1 ≤ n)
    {B η : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B)
    (hB : IsUniformlySmoothField B) (hη : IsUniformlySmoothField η) (t : ℝ) (x : MiwaSpace ι) :
    extDeriv (darbouxCSForm n (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t))) x =
      (t ^ (n + 1)) • miwaSeriesCLM (2 * (n + 1)) (∏ r : Fin (n + 1),
        (let drv : Fin (2 * (n + 1)) := ⟨2 * r.val, by omega⟩
         let row : Fin (2 * (n + 1)) := ⟨2 * r.val + 1, by omega⟩
         let col : Fin (2 * (n + 1)) := ⟨2 * ((r.val + 1) % (n + 1)) + 1,
           by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩
         boundedFamilyPrecompCLM (fun idx : Fin (2 * (n + 1)) → ι ↦
           (idx drv, idx row, idx col)) (hη.partialLpLift x) -
         boundedFamilyPrecompCLM (fun idx ↦ (idx row, idx drv)) (hB.lpLift x) *
           boundedFamilyPrecompCLM (fun idx ↦ (idx drv, idx col)) (hη.lpLift x) -
         boundedFamilyPrecompCLM (fun idx ↦ (idx row, idx drv)) (hη.lpLift x) *
           boundedFamilyPrecompCLM (fun idx ↦ (idx drv, idx col)) (hB.lpLift x) -
         t • (boundedFamilyPrecompCLM (fun idx ↦ (idx row, idx drv)) (hη.lpLift x) *
           boundedFamilyPrecompCLM (fun idx ↦ (idx drv, idx col)) (hη.lpLift x)))) := by
  rw [extDeriv_darbouxCSForm, darbouxTrCurvPowForm_def, ← map_smul]
  refine miwaSeriesCLM_eq_of_injective _ _ fun idx hinj ↦ ?_
  let φ : BoundedFamily (Fin (2 * (n + 1)) → ι) →* ℝ :=
    { toFun := fun g ↦ g idx, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  rw [darbouxTrCurvPowLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    show ∀ f : Fin (n + 1) → BoundedFamily (Fin (2 * (n + 1)) → ι),
      (∏ r, f r) idx = ∏ r, f r idx from fun f ↦ map_prod φ f Finset.univ,
    show t ^ (n + 1) = ∏ _ : Fin (n + 1), t from by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply, hB.lpLift_apply, hη.lpLift_apply,
    hη.partialLpLift_apply]
  obtain ⟨hab, hbc, hac⟩ := darbouxTrCurvPowLp_factor_distinct (by omega : 2 ≤ n + 1) hinj r
  rw [darbouxResidual_add_smul hB hη,
    hSol.darbouxResidual_eq_zero x hbc hac.symm hab.symm, zero_add]

/-- Diagonal-entry modification of `expDarbouxField` refuting printed Eq. (3.7). -/
noncomputable def diagModifiedExpField (i j : ℤ) (x : MiwaSpace ℤ) : ℝ :=
  expDarbouxField i j x + if i = 0 ∧ j = 0 then Real.sin (x 1) else 0
theorem diagModifiedExpField_def (i j : ℤ) (x : MiwaSpace ℤ) : diagModifiedExpField i j x =
    expDarbouxField i j x + if i = 0 ∧ j = 0 then Real.sin (x 1) else 0 := by rfl
theorem isUniformlySmoothField_diagModifiedExpField :
    IsUniformlySmoothField diagModifiedExpField :=
  isUniformlySmoothField_expDarbouxField.add (isUniformlySmoothField_ite_sin 0 0 1)
theorem isDarbouxKPSolution_diagModifiedExpField : IsDarbouxKPSolution diagModifiedExpField := by
  rw [isDarbouxKPSolution_iff]
  refine ⟨isUniformlySmoothField_diagModifiedExpField.contDiff, fun x {i j k} hij hjk hik ↦ ?_⟩
  have heq (u v : ℤ) (huv : u ≠ v) : diagModifiedExpField u v = expDarbouxField u v :=
    funext fun y ↦ by simp [diagModifiedExpField_def, show ¬(u = 0 ∧ v = 0) from fun ⟨a, b⟩ ↦
      huv (a.trans b.symm)]
  rw [heq i j hij, heq i k hik, heq k j hjk.symm]
  exact ((isDarbouxKPSolution_iff _).mp isDarbouxKPSolution_expDarbouxField).2 x hij hjk hik

/-- Source-erratum counterexample to the printed Eq. (3.7) at `n = 1`. -/
theorem eq_3_7_printed_exponent_counterexample :
    IsDarbouxKPSolution diagModifiedExpField ∧
      IsUniformlySmoothField diagModifiedExpField ∧
      extDeriv (darbouxCSForm 1 diagModifiedExpField
        isUniformlySmoothField_diagModifiedExpField) = 0 ∧
      darbouxTrCurvPowForm 1 diagModifiedExpField
        isUniformlySmoothField_diagModifiedExpField 0 ![miwaBasisVec 1, miwaBasisVec 0] = 1 ∧
      darbouxTrCurvPowForm 1 diagModifiedExpField
        isUniformlySmoothField_diagModifiedExpField ≠ 0 := by
  have hSol := isDarbouxKPSolution_diagModifiedExpField
  have hB := isUniformlySmoothField_diagModifiedExpField
  have hres (u w z : ℤ) : darbouxResidual diagModifiedExpField u w z 0 =
      darbouxResidual expDarbouxField u w z 0 + if (w = 0 ∧ z = 0) ∧ u = 1 then 1 else 0 := by
    rw [show diagModifiedExpField = fun i j y ↦ expDarbouxField i j y + (1 : ℝ) *
          (if i = 0 ∧ j = 0 then Real.sin (y 1) else 0) from funext fun _ ↦ funext fun _ ↦
          funext fun _ ↦ by simp [diagModifiedExpField_def],
      darbouxResidual_exp_pert_zero (isUniformlySmoothField_ite_sin 0 0 1) (fun _ _ ↦ by simp) 1,
      partialXi_ite_sin_zero, one_mul]
  have heval : darbouxTrCurvPowForm 1 diagModifiedExpField hB 0 ![miwaBasisVec 1, miwaBasisVec 0] =
      1 := by
    have hne : (0 : ℤ) ≠ 1 ∧ (1 : ℤ) ≠ 0 := by decide
    rw [darbouxTrCurvPowForm_def, show (![miwaBasisVec 1, miwaBasisVec 0] : Fin 2 → MiwaSpace ℤ) =
        fun r ↦ miwaBasisVec (![1, 0] r) from funext fun r ↦ by fin_cases r <;> rfl,
      miwaSeriesCLM_basis, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1}
        from by decide, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    simp [darbouxTrCurvPowLp_apply, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
      hres, darbouxResidual_def, partialXi_expDarbouxField_self, expDarbouxField_zero, hne.1,
      hne.2]
  exact ⟨hSol, hB, extDeriv_darbouxCSForm_eq_zero_of_isDarbouxKPSolution hSol hB (le_refl 1),
    heval, fun h0 ↦ by rw [h0] at heval; simp at heval⟩

/-- Source-erratum counterexample to literal `p_j, p_j, p_k` different (`i = j ≠ k`) in
`\eqref{eq:Beqs}`: `darbouxResidual expDarbouxField 1 0 0 0 = 1 ≠ 0`. -/
theorem eq_Beqs_distinct_indices_typo_counterexample :
    darbouxResidual expDarbouxField 1 0 0 0 = 1 ∧
      darbouxResidual expDarbouxField 1 0 0 0 ≠ 0 := by
  have h100 : darbouxResidual expDarbouxField 1 0 0 0 = 1 := by
    rw [darbouxResidual_def, partialXi_expDarbouxField_self, expDarbouxField_zero,
      expDarbouxField_zero]; simp [show (1 : ℤ) ≠ 0 from by decide, show (0 : ℤ) ≠ 1 from by decide]
  exact ⟨h100, by rw [h100]; exact one_ne_zero⟩
end RepairedEq37AndErrata

end Papers.arxiv_2305_03182
