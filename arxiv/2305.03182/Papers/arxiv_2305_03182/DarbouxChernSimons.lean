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

public import Papers.arxiv_2305_03182.DarbouxKP
public import Papers.arxiv_2305_03182.HigherChernSimons

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Darboux-KP System as an Infinite-Dimensional Chern-Simons Multiform Theory

Section 3 (lines 380–462) and Section 1 criticality `\delta\mathrm{d}\mathsf{L} = 0` (line 255)
of `arXiv:2305.03182v1` on `MiwaSpace ι`, verified under standard Lean axioms: `restrictedConn`,
`altRestrictedConn`, `restrictedCurvEntry`, `darbouxCS3Form`, `darbouxCSForm`,
`darbouxTrCurvPowForm`, `extDeriv_darbouxCSForm`, and
`variation_extDeriv_darbouxKPLagrangian3Form_eq_zero`.
Erratum (Section 3, l. 457): `\mathrm{d}\mathsf{L}^{(2n+1)}` writes `\mathrm{Tr}(F_B^{\wedge n})`
and `B_{j_n l_l}` instead of `\mathrm{Tr}(F_B^{\wedge (n+1)})` and `B_{j_n l_n}`.
-/

public section
namespace Papers.arxiv_2305_03182
open ContinuousAlternatingMap
open scoped ContDiff

section RestrictedConnection
variable {ι : Type*}

private lemma dXi_eq_const (p : ι) : dXi p = fun _ ↦ dXi p 0 := funext fun _ ↦ by ext v; simp
private lemma contDiff_precompLp {α : Type*} (g : α → ι × ι) {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) :
    ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hB.lpLift x) :=
  (boundedFamilyPrecompCLM g).contDiff.comp hB.contDiff_lpLift
private lemma contDiff_precompPartialLp {α : Type*} (g : α → ι × ι × ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hB : IsUniformlySmoothField B) :
    ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hB.partialLpLift x) :=
  (boundedFamilyPrecompCLM g).contDiff.comp hB.contDiff_partialLpLift
private lemma miwaSeriesCLM_apply_of_range {k : ℕ} [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    (t : BoundedFamily (Fin k → ι)) (x : MiwaSpace ι) (v : Fin k → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    miwaSeriesCLM k t v = ∑ α : Fin k → Fin m, t (e ∘ α) * dXiWedge k (e ∘ α) x v := by
  rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset t x v (Finset.image e Finset.univ) hv]
  have himg : Finset.image (fun α : Fin k → Fin m ↦ e ∘ α) Finset.univ =
      Fintype.piFinset (fun _ : Fin k ↦ Finset.image e Finset.univ) := by
    ext idx; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun ⟨α, hα⟩ r ↦ ⟨α r, congrFun hα r⟩,
      fun h ↦ ⟨fun r ↦ (h r).choose, funext fun r ↦ (h r).choose_spec⟩⟩
  rw [← himg, Finset.sum_image]; exact fun _ _ _ _ h ↦ funext fun r ↦ e.injective (congrFun h r)

/-- Restricted matrix connection 1-form `\boldsymbol{B}` (`\eqref{eq:B}`) on `e : Fin m ↪ ι`. -/
noncomputable def restrictedConn {m : ℕ} (e : Fin m ↪ ι) (B : ι → ι → MiwaSpace ι → ℝ) :
    MatrixDiffForm (MiwaSpace ι) m 1 := fun a b x ↦ B (e a) (e b) x • dXi (e a) x
theorem restrictedConn_def {m : ℕ} (e : Fin m ↪ ι) (B : ι → ι → MiwaSpace ι → ℝ) :
    restrictedConn e B = fun a b x ↦ B (e a) (e b) x • dXi (e a) x := by rfl
@[simp] theorem restrictedConn_apply {m : ℕ} (e : Fin m ↪ ι) (B : ι → ι → MiwaSpace ι → ℝ)
    (a b : Fin m) (x : MiwaSpace ι) :
    restrictedConn e B a b x = B (e a) (e b) x • dXi (e a) x := by rfl

/-- Alternative restricted connection 1-form `\boldsymbol{C}` (Section 3, Footnote 3). -/
noncomputable def altRestrictedConn {m : ℕ} (e : Fin m ↪ ι) (C : ι → ι → MiwaSpace ι → ℝ) :
    MatrixDiffForm (MiwaSpace ι) m 1 := fun a b x ↦ (-C (e a) (e b) x) • dXi (e b) x
theorem altRestrictedConn_def {m : ℕ} (e : Fin m ↪ ι) (C : ι → ι → MiwaSpace ι → ℝ) :
    altRestrictedConn e C = fun a b x ↦ (-C (e a) (e b) x) • dXi (e b) x := by rfl
@[simp] theorem altRestrictedConn_apply {m : ℕ} (e : Fin m ↪ ι) (C : ι → ι → MiwaSpace ι → ℝ)
    (a b : Fin m) (x : MiwaSpace ι) :
    altRestrictedConn e C a b x = (-C (e a) (e b) x) • dXi (e b) x := by rfl

theorem isSmoothMatrixForm_restrictedConn {m : ℕ} (e : Fin m ↪ ι) {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : ∀ i j, ContDiff ℝ ∞ (B i j)) : IsSmoothMatrixForm (restrictedConn e B) :=
  isSmoothMatrixForm_iff.mpr fun a b ↦
    (hB (e a) (e b)).smul ((dXi_eq_const (e a)).symm ▸ contDiff_const)
theorem IsUniformlySmoothField.isSmoothMatrixForm_restrictedConn {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} (hB : IsUniformlySmoothField B) :
    IsSmoothMatrixForm (restrictedConn e B) :=
  Papers.arxiv_2305_03182.isSmoothMatrixForm_restrictedConn e hB.contDiff
theorem isSmoothMatrixForm_altRestrictedConn {m : ℕ} (e : Fin m ↪ ι)
    {C : ι → ι → MiwaSpace ι → ℝ} (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) :
    IsSmoothMatrixForm (altRestrictedConn e C) :=
  isSmoothMatrixForm_iff.mpr fun a b ↦
    (hC (e a) (e b)).neg.smul ((dXi_eq_const (e b)).symm ▸ contDiff_const)
theorem IsUniformlySmoothField.isSmoothMatrixForm_altRestrictedConn {m : ℕ} (e : Fin m ↪ ι)
    {C : ι → ι → MiwaSpace ι → ℝ} (hC : IsUniformlySmoothField C) :
    IsSmoothMatrixForm (altRestrictedConn e C) :=
  Papers.arxiv_2305_03182.isSmoothMatrixForm_altRestrictedConn e hC.contDiff

private noncomputable def eqMask2 (k : ι) : BoundedFamily (Fin 2 → ι) := by
  classical
  exact boundedFamilyMk (fun idx : Fin 2 → ι ↦ if idx 1 = k then 1 else 0) 1 fun _ ↦ by
    split_ifs <;> norm_num

/-- `\ell^\infty` coefficient family for the `(k, l)` curvature entry `(\boldsymbol{F}_B)_{k l}`.
-/
noncomputable def restrictedCurvLp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (k l : ι) (x : MiwaSpace ι) : BoundedFamily (Fin 2 → ι) :=
  eqMask2 k *
    (boundedFamilyPrecompCLM (fun idx : Fin 2 → ι ↦ (idx 0, k, l)) (hB.partialLpLift x) -
     boundedFamilyPrecompCLM (fun idx : Fin 2 → ι ↦ (k, idx 0)) (hB.lpLift x) *
     boundedFamilyPrecompCLM (fun idx : Fin 2 → ι ↦ (idx 0, l)) (hB.lpLift x))
@[simp] theorem restrictedCurvLp_apply [DecidableEq ι] (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (k l : ι) (x : MiwaSpace ι) (idx : Fin 2 → ι) :
    restrictedCurvLp B hB k l x idx =
      if idx 1 = k then darbouxResidual B (idx 0) k l x else 0 := by
  classical
  simp only [restrictedCurvLp, eqMask2, boundedFamily_mul_apply, boundedFamilyMk_apply,
    lp.coeFn_sub, Pi.sub_apply, boundedFamilyPrecompCLM_apply, hB.partialLpLift_apply,
    hB.lpLift_apply, darbouxResidual_def]; split_ifs <;> ring
theorem contDiff_restrictedCurvLp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (k l : ι) : ContDiff ℝ ∞ (restrictedCurvLp B hB k l) :=
  contDiff_const.mul ((contDiff_precompPartialLp _ hB).sub
    ((contDiff_precompLp _ hB).mul (contDiff_precompLp _ hB)))

/-- Infinite-dimensional curvature 2-form entry `(\boldsymbol{F}_B)_{k l}` (`main.tex:403`). -/
noncomputable def restrictedCurvEntry (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (k l : ι) : MiwaSpace ι → MiwaSpace ι [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x ↦ miwaSeriesCLM 2 (restrictedCurvLp B hB k l x)
theorem restrictedCurvEntry_def (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (k l : ι) (x : MiwaSpace ι) :
    restrictedCurvEntry B hB k l x = miwaSeriesCLM 2 (restrictedCurvLp B hB k l x) := by rfl
theorem contDiff_restrictedCurvEntry (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (k l : ι) : ContDiff ℝ ∞ (restrictedCurvEntry B hB k l) :=
  (miwaSeriesCLM 2).contDiff.comp (contDiff_restrictedCurvLp B hB k l)

private lemma sum_piFinset_equiv {α : Type*} {k : ℕ} (S : Fin k → Finset ι) (T : Finset α)
    (e : α ≃ (Fin k → ι)) (he : ∀ a, a ∈ T ↔ ∀ r, e a r ∈ S r) (f : (Fin k → ι) → ℝ) :
    (∑ idx ∈ Fintype.piFinset S, f idx) = ∑ a ∈ T, f (e a) := by
  classical
  rw [← show Finset.map e.toEmbedding T = Fintype.piFinset S from by
    ext idx; simp [Finset.mem_map_equiv, Fintype.mem_piFinset, he], Finset.sum_map]; rfl
private def pairEquivFin2 (α : Type*) : α × α ≃ (Fin 2 → α) where
  toFun p := ![p.1, p.2]; invFun f := (f 0, f 1)
  left_inv _ := rfl; right_inv f := funext fun m ↦ by fin_cases m <;> rfl
private lemma pairEquivFin2_apply {α : Type*} (p : α × α) : pairEquivFin2 α p = ![p.1, p.2] := rfl
private lemma sum_perm_fin2_sign (g : Fin 2 → Fin 2 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℝ) * g (σ 0) (σ 1) = g 0 1 - g 1 0 := by
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := 0)).symm, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Equiv.Perm.decomposeFin'_symm,
    Equiv.Perm.decomposeFin'Symm_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
    Equiv.Perm.decomposeFin'Symm_succ, Equiv.Perm.sign_decomposeFin'Symm, map_one, Fin.succAbove]
  norm_num; ring

theorem restrictedCurvEntry_apply (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (k l : ι) (x : MiwaSpace ι) (v : Fin 2 → MiwaSpace ι) :
    restrictedCurvEntry B hB k l x v =
      (∑ j ∈ (v 0).support, darbouxResidual B j k l x * v 0 j) * v 1 k -
        (∑ j ∈ (v 1).support, darbouxResidual B j k l x * v 1 j) * v 0 k := by
  classical
  rw [restrictedCurvEntry_def, miwaSeriesCLM_apply]
  have hp (σ : Equiv.Perm (Fin 2)) : (∑ idx ∈ Fintype.piFinset (fun m : Fin 2 ↦
      (v (σ m)).support), restrictedCurvLp B hB k l x idx * ∏ m : Fin 2, v (σ m) (idx m)) =
      (∑ j ∈ (v (σ 0)).support, darbouxResidual B j k l x * v (σ 0) j) * v (σ 1) k := by
    rw [sum_piFinset_equiv _ ((v (σ 0)).support ×ˢ (v (σ 1)).support) (pairEquivFin2 ι)
        (fun _ ↦ by simp [pairEquivFin2_apply, Fin.forall_fin_two]), Finset.sum_product]
    simp_rw [Fin.prod_univ_two, restrictedCurvLp_apply, pairEquivFin2_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hk : k ∈ (v (σ 1)).support
    · rw [Finset.sum_eq_single k (fun _ _ hb ↦ by simp [hb]) (fun h ↦ absurd hk h)]; simp; ring
    · simp only [Finsupp.notMem_support_iff.mp hk, mul_zero]
      exact Finset.sum_eq_zero fun _ hb ↦ by simp [show _ ≠ k from fun h ↦ hk (h ▸ hb)]
  simp_rw [hp]; exact sum_perm_fin2_sign fun a b ↦
    (∑ j ∈ (v a).support, darbouxResidual B j k l x * v a j) * v b k
theorem restrictedCurvEntry_basis (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) {j k l : ι} (hjk : j ≠ k) (x : MiwaSpace ι) :
    restrictedCurvEntry B hB k l x ![miwaBasisVec j, miwaBasisVec k] =
      darbouxResidual B j k l x := by
  rw [restrictedCurvEntry_apply]
  simp [support_miwaBasisVec, miwaBasisVec_apply_self, miwaBasisVec_apply_of_ne hjk]

private lemma dXiWedge_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (idx : Fin k₁ → ι) (x : MiwaSpace ι)
    (v : Fin k₂ → MiwaSpace ι) :
    dXiWedge k₁ idx x (v ∘ Fin.cast h) = dXiWedge k₂ (idx ∘ Fin.cast h.symm) x v := by subst h; rfl
private lemma wedge_dXiWedge (k l : ℕ) (idx : Fin k → ι) (jdx : Fin l → ι) (x : MiwaSpace ι) :
    (dXiWedge k idx x).wedge (dXiWedge l jdx x) = dXiWedge (k + l) (Fin.append idx jdx) x := by
  apply AltAlgebra.of_injective (k + l); rw [← AltAlgebra.of_mul_of]
  have hcast : ∀ {a b : ℕ} (h : a = b) (u : Fin a → ι),
      AltAlgebra.of a (dXiWedge a u x) = AltAlgebra.of b (dXiWedge b (u ∘ Fin.cast h.symm) x) := by
    intro _ _ h _; subst h; rfl
  induction k with
  | zero =>
    rw [dXiWedge_zero, ← AltAlgebra.one_eq_of_zero, one_mul, Fin.append_left_nil idx jdx rfl]
    exact hcast (Nat.zero_add l).symm _
  | succ k ih =>
    have hcomp : Fin.cons (idx 0) (Fin.append (fun m ↦ idx m.succ) jdx) ∘
        Fin.cast (Nat.add_right_comm k 1 l) = Fin.append idx jdx := by
      rw [← Fin.append_cons]; exact congrArg (Fin.append · jdx) (funext (Fin.cases rfl fun _ ↦ rfl))
    rw [dXiWedge_succ k idx x, AltAlgebra.of_domDomCongr (Nat.add_comm 1 k), ← AltAlgebra.of_mul_of,
      mul_assoc, ih, AltAlgebra.of_mul_of, ← AltAlgebra.of_domDomCongr (Nat.add_comm 1 (k + l)),
      show domDomCongr (finCongr (Nat.add_comm 1 (k + l))) ((dXi (idx 0) x).wedge
        (dXiWedge (k + l) (Fin.append (fun m ↦ idx m.succ) jdx) x)) = dXiWedge (k + l + 1)
          (Fin.cons (idx 0) (Fin.append (fun m ↦ idx m.succ) jdx)) x from by
        rw [dXiWedge_succ]; simp only [Fin.cons_zero, Fin.cons_succ],
      hcast (Nat.add_right_comm k 1 l).symm, hcomp]

private lemma extDeriv_smul_dXi_range [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    {f : MiwaSpace ι → ℝ} {x : MiwaSpace ι} (hf : DifferentiableAt ℝ f x) (p : ι)
    {v : Fin 2 → MiwaSpace ι} (hv : (v 0).support ∪ (v 1).support ⊆ Finset.image e Finset.univ) :
    extDeriv (fun y ↦ f y • dXi p y) x v =
      ∑ r : Fin m, partialXi (e r) f x * dXiWedge 2 ![e r, p] x v := by
  let S := Finset.image e Finset.univ
  have hp (i : Fin 2) (hr : (v i).support ⊆ S) :
      fderiv ℝ (fun y ↦ (f y • dXi p y) (i.removeNth v)) x (v i) =
        (∑ j ∈ S, partialXi j f x * v i j) * i.removeNth v 0 p := by
    rw [show (fun y ↦ (f y • dXi p y) (i.removeNth v)) = (i.removeNth v 0 p) • f from
        funext fun y ↦ by simp [ContinuousAlternatingMap.smul_apply, dXi_apply, mul_comm],
      (hf.hasFDerivAt.const_smul _).fderiv, _root_.smul_apply, smul_eq_mul,
      fderiv_apply_eq_sum_partialXi, Finsupp.sum, Finset.sum_subset hr fun _ _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, zero_mul], Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdw (j : ι) : dXiWedge 2 ![j, p] x v = v 0 j * v 1 p - v 1 j * v 0 p := by
    rw [dXiWedge_apply]; simp_rw [Fin.prod_univ_two]
    exact sum_perm_fin2_sign fun a b ↦ v a j * v b p
  rw [extDeriv_apply (hf.fun_smul ((dXi_eq_const p).symm ▸ differentiableAt_const _)) v,
    Fin.sum_univ_two, ← Finset.sum_image (f := fun j ↦ partialXi j f x * dXiWedge 2 ![j, p] x v)
      fun _ _ _ _ h ↦ e.injective h]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    hp 0 (Finset.subset_union_left.trans hv), hp 1 (Finset.subset_union_right.trans hv), hdw,
    Fin.removeNth_apply, Fin.succAbove, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
    ← Finset.sum_mul]; norm_num; ring

private noncomputable def deformedCurvComp (B : ι → ι → MiwaSpace ι → ℝ) (lam : ℝ)
    (a b c : ι) (x : MiwaSpace ι) : ℝ :=
  lam * partialXi a (B b c) x - lam ^ 2 * (B b a x * B a c x)
private noncomputable def rangeProj {m : ℕ} (e : Fin m ↪ ι) : MiwaSpace ι →L[ℝ] MiwaSpace ι :=
  ∑ r : Fin m, (miwaCoordCLM (e r)).smulRight (miwaBasisVec (e r))
private lemma rangeProj_apply_coord {m : ℕ} (e : Fin m ↪ ι) (u : MiwaSpace ι) (s : Fin m) :
    rangeProj e u (e s) = u (e s) := by
  classical
  rw [rangeProj, _root_.sum_apply, ← Finsupp.applyAddHom_apply, _root_.map_sum,
    Finset.sum_eq_single s (fun r _ hr ↦ by simp [miwaBasisVec_apply_of_ne (e.injective.ne hr)])
      (fun h ↦ absurd (Finset.mem_univ s) h)]
  simp [miwaBasisVec_apply_self]
private lemma rangeProj_support [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι) (u : MiwaSpace ι) :
    (rangeProj e u).support ⊆ Finset.image e Finset.univ := by
  intro i hi; by_contra hni; apply Finsupp.mem_support_iff.mp hi
  rw [rangeProj, _root_.sum_apply, ← Finsupp.applyAddHom_apply, _root_.map_sum]
  exact Finset.sum_eq_zero fun r _ ↦ by
    simp [miwaBasisVec_apply_of_ne (fun h ↦ hni (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h⟩))]
private lemma rangeProj_eq_self [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι) {u : MiwaSpace ι}
    (hu : u.support ⊆ Finset.image e Finset.univ) : rangeProj e u = u := by
  ext i; by_cases hi : i ∈ Finset.image e Finset.univ
  · rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact rangeProj_apply_coord e u r
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hi (rangeProj_support e u h),
      Finsupp.notMem_support_iff.mp fun h ↦ hi (hu h)]

private def MatrixOnRange {m k : ℕ} (e : Fin m ↪ ι) (M : MatrixDiffForm (MiwaSpace ι) m k)
    (x : MiwaSpace ι) (K : (Fin k → Fin m) → Fin m → Fin m → ℝ) : Prop :=
  ∀ a b, (M a b x).compContinuousLinearMap (rangeProj e) =
    ∑ α : Fin k → Fin m, K α a b • dXiWedge k (e ∘ α) x
private lemma wedge_sum_dXiWedge {k l m : ℕ} (e : Fin m ↪ ι) (x : MiwaSpace ι)
    (c₁ : (Fin k → Fin m) → ℝ) (c₂ : (Fin l → Fin m) → ℝ) :
    (∑ α : Fin k → Fin m, c₁ α • dXiWedge k (e ∘ α) x).wedge
        (∑ β : Fin l → Fin m, c₂ β • dXiWedge l (e ∘ β) x) =
      ∑ γ : Fin (k + l) → Fin m,
        (c₁ (γ ∘ Fin.castAdd l) * c₂ (γ ∘ Fin.natAdd k)) • dXiWedge (k + l) (e ∘ γ) x := by
  let W := pairedWedgeCLM (E := MiwaSpace ι) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
    (k := k) (l := l) (ContinuousLinearMap.mul ℝ ℝ)
  have hcomp (α : Fin k → Fin m) (β : Fin l → Fin m) :
      e ∘ Fin.append α β = Fin.append (e ∘ α) (e ∘ β) :=
    funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  rw [wedge_def, ← pairedWedgeCLM_apply]; change W _ _ = _
  rw [map_sum W, _root_.sum_apply]
  simp_rw [map_smul, _root_.smul_apply, _root_.map_sum, Finset.smul_sum, map_smul, smul_smul,
    show ∀ α β, W (dXiWedge k (e ∘ α) x) (dXiWedge l (e ∘ β) x) =
      dXiWedge (k + l) (e ∘ Fin.append α β) x from fun α β ↦ by
      simp only [W, pairedWedgeCLM_apply, ← wedge_def, wedge_dXiWedge, hcomp]]
  let eApp : (Fin k → Fin m) × (Fin l → Fin m) ≃ (Fin (k + l) → Fin m) :=
    { toFun := fun q ↦ Fin.append q.1 q.2, invFun := fun γ ↦ (γ ∘ Fin.castAdd l, γ ∘ Fin.natAdd k)
      left_inv := fun _ ↦ Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
      right_inv := fun _ ↦ funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i }
  symm; rw [← Equiv.sum_comp eApp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only [eApp, Equiv.coe_fn_mk]
  rw [show Fin.append α β ∘ Fin.castAdd l = α from funext (Fin.append_left α β),
    show Fin.append α β ∘ Fin.natAdd k = β from funext (Fin.append_right α β)]
private lemma matrixOnRange_wedgeMat {m k l : ℕ} {e : Fin m ↪ ι}
    {M : MatrixDiffForm (MiwaSpace ι) m k} {N : MatrixDiffForm (MiwaSpace ι) m l}
    {x : MiwaSpace ι} {K₁ : (Fin k → Fin m) → Fin m → Fin m → ℝ}
    {K₂ : (Fin l → Fin m) → Fin m → Fin m → ℝ}
    (p : Fin l) (hK₂ : ∀ β a b, β p ≠ a → K₂ β a b = 0)
    (h₁ : MatrixOnRange e M x K₁) (h₂ : MatrixOnRange e N x K₂) :
    MatrixOnRange e (wedgeMat M N) x (fun γ a b ↦
      K₁ (γ ∘ Fin.castAdd l) a (γ (Fin.natAdd k p)) *
        K₂ (γ ∘ Fin.natAdd k) (γ (Fin.natAdd k p)) b) := by
  intro a b; ext v
  simp only [compContinuousLinearMap_apply, wedgeMat_apply, ContinuousAlternatingMap.sum_apply]
  have hterm (r : Fin m) : ((M a r x).wedge (N r b x)) (rangeProj e ∘ v) =
      (∑ γ : Fin (k + l) → Fin m, (K₁ (γ ∘ Fin.castAdd l) a r *
        K₂ (γ ∘ Fin.natAdd k) r b) • dXiWedge (k + l) (e ∘ γ) x) v := by
    rw [show ((M a r x).wedge (N r b x)) (rangeProj e ∘ v) =
        (((M a r x).compContinuousLinearMap (rangeProj e)).wedge
          ((N r b x).compContinuousLinearMap (rangeProj e))) v from by
        rw [wedge_compContinuousLinearMap]; rfl,
      h₁ a r, h₂ r b, wedge_sum_dXiWedge]
  simp_rw [hterm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_eq_single (γ (Fin.natAdd k p))
    (fun r _ hr ↦ by rw [hK₂ _ r b (Ne.symm hr), mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
private lemma trForm_of_matrixOnRange [DecidableEq ι] {m k : ℕ} {e : Fin m ↪ ι}
    {M : MatrixDiffForm (MiwaSpace ι) m k} {x : MiwaSpace ι}
    {K : (Fin k → Fin m) → Fin m → Fin m → ℝ}
    (p : Fin k) (hK : ∀ α a b, α p ≠ a → K α a b = 0) (hM : MatrixOnRange e M x K)
    (v : Fin k → MiwaSpace ι) (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    trForm M x v = ∑ α : Fin k → Fin m, K α (α p) (α p) * dXiWedge k (e ∘ α) x v := by
  have hev (a b) : M a b x v = ∑ α : Fin k → Fin m, K α a b * dXiWedge k (e ∘ α) x v := by
    have hv' : (fun r ↦ rangeProj e (v r)) = v := funext fun r ↦ rangeProj_eq_self e (hv r)
    simpa [compContinuousLinearMap_apply, Function.comp_def, hv',
      ContinuousAlternatingMap.sum_apply, smul_eq_mul] using
      congrArg (fun φ : MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ ↦ φ v) (hM a b)
  rw [trForm_apply, ContinuousAlternatingMap.sum_apply]; simp_rw [hev _ _]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← Finset.sum_mul, Finset.sum_eq_single (α p) (fun _ _ ha ↦ hK α _ _ (Ne.symm ha))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
private lemma matrixOnRange_restrictedConn {m : ℕ} (e : Fin m ↪ ι)
    (B : ι → ι → MiwaSpace ι → ℝ) (x : MiwaSpace ι) :
    MatrixOnRange e (restrictedConn e B) x
      (fun α a b ↦ if α 0 = a then B (e a) (e b) x else 0) := by
  intro a b; ext v
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m)).symm, Finset.sum_eq_single a
    (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp [restrictedConn_apply, dXiWedge_apply, rangeProj_apply_coord]
private lemma matrixOnRange_deformedCurvature {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hB : ∀ i j, DifferentiableAt ℝ (B i j) x) (lam : ℝ) :
    MatrixOnRange e (deformedCurvature (restrictedConn e B) lam) x
      (fun α a b ↦ if α 1 = a then deformedCurvComp B lam (e (α 0)) (e a) (e b) x else 0) := by
  classical
  intro a b; ext v
  have hdw (r : Fin m) :
      dXiWedge 2 ![e r, e a] x (rangeProj e ∘ v) = dXiWedge 2 ![e r, e a] x v := by
    rw [dXiWedge_apply, dXiWedge_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ congr_arg _ (Finset.prod_congr rfl fun s _ ↦ ?_)
    fin_cases s <;> [exact rangeProj_apply_coord e (v (σ 0)) r;
      exact rangeProj_apply_coord e (v (σ 1)) a]
  have hquad : (∑ r : Fin m, ContinuousAlternatingMap.wedge (restrictedConn e B a r x)
      (restrictedConn e B r b x) (rangeProj e ∘ v)) =
      ∑ r : Fin m, (-(B (e a) (e r) x * B (e r) (e b) x)) * dXiWedge 2 ![e r, e a] x v :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp only [restrictedConn_apply, wedge_smul_left, wedge_smul_right,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← dXiWedge_two]
      rw [show ![e a, e r] = ![e r, e a] ∘ Equiv.swap 0 1 by ext i; fin_cases i <;> rfl,
        dXiWedge_comp_perm ![e r, e a] (Equiv.swap 0 1) x, Equiv.Perm.sign_swap (by decide),
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hdw r]; simp; ring
  have hed := extDeriv_smul_dXi_range e (hB (e a) (e b)) (e a) (v := rangeProj e ∘ v)
    (Finset.union_subset (rangeProj_support e (v 0)) (rangeProj_support e (v 1)))
  simp_rw [hdw] at hed
  simp only [compContinuousLinearMap_apply, deformedCurvature_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.sum_apply]
  rw [show extDeriv (restrictedConn e B a b) x (rangeProj e ∘ v) =
    extDeriv (fun y ↦ B (e a) (e b) y • dXi (e a) y) x (rangeProj e ∘ v) from rfl, hed, hquad,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Equiv.sum_comp (pairEquivFin2 (Fin m)), Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun r _ ↦ by
      simp [pairEquivFin2_apply, hc]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  exact Finset.sum_congr rfl fun r _ ↦ by
    have hc : e ∘ ![r, a] = ![e r, e a] := by ext i; fin_cases i <;> rfl
    simp [deformedCurvComp, pairEquivFin2_apply, hc]; ring

/-- Agreement of `curvatureForm (restrictedConn e B) a b` with
`restrictedCurvEntry B hB (e a) (e b)` on tangent vectors supported in
`Finset.image e Finset.univ`. -/
theorem curvatureForm_restrictedConn_eq_restrictedCurvEntry_of_subset [DecidableEq ι] {m : ℕ}
    (e : Fin m ↪ ι) (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (a b : Fin m) (x : MiwaSpace ι) (v : Fin 2 → MiwaSpace ι)
    (hv : (v 0).support ∪ (v 1).support ⊆ Finset.image e Finset.univ) :
    curvatureForm (restrictedConn e B) a b x v = restrictedCurvEntry B hB (e a) (e b) x v := by
  have hv' r : (v r).support ⊆ Finset.image e Finset.univ := by
    fin_cases r <;> [exact Finset.subset_union_left.trans hv;
      exact Finset.subset_union_right.trans hv]
  have hM := congrArg (fun φ : MiwaSpace ι [⋀^Fin 2]→L[ℝ] ℝ ↦ φ v)
    (matrixOnRange_deformedCurvature e
      (fun i j ↦ ((hB.contDiff i j).differentiable (by simp)).differentiableAt (x := x)) 1 a b)
  simp only [deformedCurvature_one, compContinuousLinearMap_apply, Function.comp_def,
    rangeProj_eq_self e (hv' _), ContinuousAlternatingMap.sum_apply] at hM
  rw [hM, restrictedCurvEntry_def, miwaSeriesCLM_apply_of_range e _ x v hv']
  exact Finset.sum_congr rfl fun α _ ↦ by
    by_cases h1 : α 1 = a <;>
      simp [h1, deformedCurvComp, darbouxResidual_def, e.injective.eq_iff, Function.comp_def]

/-- Curvature evaluation for Footnote 3 `altRestrictedConn e C` on vectors in `range e`. -/
theorem curvatureForm_altRestrictedConn_apply [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    {C : ι → ι → MiwaSpace ι → ℝ} (x : MiwaSpace ι) (a b : Fin m)
    (hC : DifferentiableAt ℝ (C (e a) (e b)) x) (v : Fin 2 → MiwaSpace ι)
    (hv : (v 0).support ∪ (v 1).support ⊆ Finset.image e Finset.univ) :
    curvatureForm (altRestrictedConn e C) a b x v =
      ∑ r : Fin m, (-darbouxResidual C (e r) (e a) (e b) x) * dXiWedge 2 ![e r, e b] x v := by
  have hed : extDeriv (altRestrictedConn e C a b) x v =
      ∑ r : Fin m, (-partialXi (e r) (C (e a) (e b)) x) * dXiWedge 2 ![e r, e b] x v := by
    rw [show extDeriv (altRestrictedConn e C a b) x v =
      extDeriv (fun y ↦ (-C (e a) (e b) y) • dXi (e b) y) x v from rfl,
      extDeriv_smul_dXi_range e hC.fun_neg (e b) hv]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [partialXi_neg]
  have hquad : (∑ r : Fin m, ContinuousAlternatingMap.wedge (altRestrictedConn e C a r x)
      (altRestrictedConn e C r b x) v) =
      ∑ r : Fin m, (C (e a) (e r) x * C (e r) (e b) x) * dXiWedge 2 ![e r, e b] x v :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp only [altRestrictedConn_apply, wedge_smul_left, wedge_smul_right,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← dXiWedge_two]; ring
  rw [curvatureForm_apply, ContinuousAlternatingMap.add_apply, hed,
    ContinuousAlternatingMap.sum_apply, hquad, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [darbouxResidual_def]; ring

/-- Basis evaluation for Footnote 3 `altRestrictedConn e C` on `![e_j, e_{e b}]` (`j ∈ range e`,
`j ≠ e b`), yielding `-darbouxResidual C j (e a) (e b) x`. -/
theorem curvatureForm_altRestrictedConn_basis {m : ℕ} (e : Fin m ↪ ι)
    {C : ι → ι → MiwaSpace ι → ℝ} (x : MiwaSpace ι) (a b : Fin m)
    (hC : DifferentiableAt ℝ (C (e a) (e b)) x) {j : ι} (hj : j ∈ Set.range e) (hjb : j ≠ e b) :
    curvatureForm (altRestrictedConn e C) a b x ![miwaBasisVec j, miwaBasisVec (e b)] =
      -darbouxResidual C j (e a) (e b) x := by
  classical
  rcases hj with ⟨r₀, rfl⟩
  rw [curvatureForm_altRestrictedConn_apply e x a b hC _ (by
      simp [support_miwaBasisVec, Finset.subset_iff]),
    show (![miwaBasisVec (e r₀), miwaBasisVec (e b)] : Fin 2 → MiwaSpace ι) =
      fun k ↦ miwaBasisVec (![e r₀, e b] k) from funext fun k ↦ by fin_cases k <;> rfl,
    Finset.sum_eq_single r₀]
  · rw [dXiWedge_basis_self (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) x, mul_one]
  · intro r _ hne; by_cases hrb : r = b
    · rw [hrb, dXiWedge_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) rfl x]; simp
    · rw [dXiWedge_basis_eq_zero_of_not_mem ⟨0, by simp [e.injective.eq_iff, hne, hrb]⟩ x, mul_zero]
  · exact fun hmem ↦ (hmem (Finset.mem_univ r₀)).elim

theorem curvatureForm_altRestrictedConn_basis_eq_zero_of_isDarbouxKPSolution {m : ℕ}
    (e : Fin m ↪ ι) {C : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution C)
    (x : MiwaSpace ι) {a b r : Fin m} (hab : a ≠ b) (hra : r ≠ a) (hrb : r ≠ b) :
    curvatureForm (altRestrictedConn e C) a b x ![miwaBasisVec (e r), miwaBasisVec (e b)] = 0 := by
  rw [curvatureForm_altRestrictedConn_basis e x a b
    ((hSol.contDiff (e a) (e b)).differentiable (by simp)).differentiableAt ⟨r, rfl⟩
    (fun h ↦ hrb (e.injective h)),
    hSol.darbouxResidual_eq_zero x (fun h ↦ hab (e.injective h))
      (fun h ↦ hrb.symm (e.injective h)) (fun h ↦ hra.symm (e.injective h)), neg_zero]
end RestrictedConnection

section DarbouxChernSimonsForms
variable {ι : Type*}

/-- Darboux-KP Chern-Simons 3-form `\mathsf{L}^{(3)} = \tfrac{1}{3} \mathsf{L}`
(`main.tex:408–410`, where `\mathcal{L}^{(3)}_{ijk} = \tfrac{2}{3!}\mathcal{L}_{ijk}`). -/
noncomputable def darbouxCS3Form (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin 3]→L[ℝ] ℝ :=
  (1 / 3 : ℝ) • darbouxKPLagrangian3Form B hB x
theorem darbouxCS3Form_def (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) : darbouxCS3Form B hB x = (1 / 3 : ℝ) • darbouxKPLagrangian3Form B hB x :=
  by rfl
theorem contDiff_darbouxCS3Form (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    ContDiff ℝ ∞ (darbouxCS3Form B hB) :=
  (contDiff_darbouxKPLagrangian3Form B hB).const_smul (1 / 3 : ℝ)
theorem darbouxCS3Form_basis (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) (p q r : ι) :
    darbouxCS3Form B hB x ![miwaBasisVec p, miwaBasisVec q, miwaBasisVec r] =
      2 * darbouxKPLagrangianComp B p q r x := by
  rw [darbouxCS3Form_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    darbouxKPLagrangian3Form_basis]; ring

private def csColIdx (n : ℕ) (s : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * ((s.val + 1) % (n + 1)),
    by have := Nat.mod_lt (s.val + 1) (by positivity : 0 < n + 1); omega⟩
private noncomputable def csFactor (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (r : Fin n) (b : Bool) :
    BoundedFamily (Fin (2 * n + 1) → ι) :=
  let row : Fin (2 * n + 1) := ⟨2 * r.val + 2, by omega⟩
  let drv : Fin (2 * n + 1) := ⟨2 * r.val + 1, by omega⟩
  if b then
    -(boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx row, idx drv)) (hB.lpLift x) *
      boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx drv, idx (csColIdx n r.succ)))
        (hB.lpLift x))
  else boundedFamilyPrecompCLM
    (fun idx : Fin (2 * n + 1) → ι ↦ (idx drv, idx row, idx (csColIdx n r.succ)))
    (hB.partialLpLift x)
private lemma contDiff_csFactor (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (r : Fin n) (b : Bool) :
    ContDiff ℝ ∞ (fun x ↦ csFactor n B hB x r b) := by
  cases b
  · exact contDiff_precompPartialLp _ hB
  · exact ((contDiff_precompLp _ hB).mul (contDiff_precompLp _ hB)).neg

/-- `\ell^\infty` coefficient family for `\mathsf{L}^{(2n+1)} = CS_{2n+1}(\boldsymbol{B})`
summed over words `w : Fin n → Bool`. -/
noncomputable def darbouxCSLp (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : BoundedFamily (Fin (2 * n + 1) → ι) :=
  let head := boundedFamilyPrecompCLM
    (fun idx : Fin (2 * n + 1) → ι ↦ (idx 0, idx (csColIdx n 0))) (hB.lpLift x)
  ∑ w : Fin n → Bool,
    ((n + 1 : ℝ) / (1 + (n : ℝ) +
        ((Finset.univ.filter fun r : Fin n ↦ w r = true).card : ℝ))) •
      (head * ∏ r : Fin n, csFactor n B hB x r (w r))
private lemma bf_prod_apply {α β : Type*} (s : Finset β) (f : β → BoundedFamily α) (a : α) :
    (∏ b ∈ s, f b) a = ∏ b ∈ s, f b a :=
  map_prod ({ toFun := fun g ↦ g a, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :
    BoundedFamily α →* ℝ) f s
@[simp] theorem darbouxCSLp_apply (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (idx : Fin (2 * n + 1) → ι) :
    darbouxCSLp n B hB x idx = ∑ w : Fin n → Bool,
      ((n + 1 : ℝ) / (1 + (n : ℝ) +
          ((Finset.univ.filter fun r : Fin n ↦ w r = true).card : ℝ))) *
        (B (idx 0) (idx ⟨2 * (1 % (n + 1)),
            by have := Nat.mod_lt 1 (by positivity : 0 < n + 1); omega⟩) x *
          ∏ r : Fin n, if w r then
            -(B (idx ⟨2 * r.val + 2, by omega⟩) (idx ⟨2 * r.val + 1, by omega⟩) x *
              B (idx ⟨2 * r.val + 1, by omega⟩) (idx ⟨2 * ((r.val + 2) % (n + 1)),
                by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩) x)
          else
            partialXi (idx ⟨2 * r.val + 1, by omega⟩)
              (B (idx ⟨2 * r.val + 2, by omega⟩) (idx ⟨2 * ((r.val + 2) % (n + 1)),
                by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩)) x) := by
  simp only [darbouxCSLp, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, boundedFamily_mul_apply, bf_prod_apply, boundedFamilyPrecompCLM_apply,
    hB.lpLift_apply]
  refine Finset.sum_congr rfl fun w _ ↦ congr_arg _ (congr_arg _ (Finset.prod_congr rfl fun r _ ↦
    by cases w r <;> simp only [csFactor, csColIdx, Bool.false_eq_true, ↓reduceIte,
      lp.coeFn_neg, Pi.neg_apply, boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply,
      hB.lpLift_apply, hB.partialLpLift_apply, Fin.val_succ]))
theorem contDiff_darbouxCSLp (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ (darbouxCSLp n B hB) :=
  ContDiff.sum fun w _ ↦ ((contDiff_precompLp _ hB).mul
    (contDiff_prod fun r _ ↦ contDiff_csFactor n B hB r (w r))).const_smul _

/-- Higher Darboux-KP Chern-Simons `(2n + 1)`-form
`\mathsf{L}^{(2n+1)} = CS_{2n+1}(\boldsymbol{B})` on `MiwaSpace ι`. -/
noncomputable def darbouxCSForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
  miwaSeriesCLM (2 * n + 1) (darbouxCSLp n B hB x)
theorem darbouxCSForm_def (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) : darbouxCSForm n B hB x = miwaSeriesCLM (2 * n + 1) (darbouxCSLp n B hB x) :=
  by rfl
theorem contDiff_darbouxCSForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ (darbouxCSForm n B hB) :=
  (miwaSeriesCLM (2 * n + 1)).contDiff.comp (contDiff_darbouxCSLp n B hB)
theorem darbouxCSForm_zero (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) (v : Fin 1 → MiwaSpace ι) :
    darbouxCSForm 0 B hB x v = ∑ i ∈ (v 0).support, B i i x * v 0 i := by
  classical
  rw [darbouxCSForm_def, miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset _ x v (v 0).support
      (fun r ↦ by rw [Subsingleton.elim r 0]), sum_piFinset_equiv _ (v 0).support
      (Equiv.funUnique (Fin 1) ι).symm (fun _ ↦ by simp [Equiv.funUnique])]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Equiv.funUnique, darbouxCSLp_apply, dXiWedge_apply]
theorem darbouxCSForm_zero_basis (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) (p : ι) : darbouxCSForm 0 B hB x ![miwaBasisVec p] = B p p x := by
  rw [darbouxCSForm_zero]; simp [support_miwaBasisVec, miwaBasisVec_apply_self]

private lemma sum_perm_fin3_sign (g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) * g (σ 0) (σ 1) (σ 2) =
      g 0 1 2 - g 0 2 1 - g 1 0 2 + g 1 2 0 + g 2 0 1 - g 2 1 0 := by
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := 1)).symm, Fintype.sum_prod_type]
  have h2 (a : Fin 3) : (∑ τ : Equiv.Perm (Fin 2), (Equiv.Perm.sign
      (Equiv.Perm.decomposeFin'Symm a τ) : ℝ) * g (Equiv.Perm.decomposeFin'Symm a τ 0)
      (Equiv.Perm.decomposeFin'Symm a τ 1) (Equiv.Perm.decomposeFin'Symm a τ 2)) =
      (-1 : ℝ) ^ a.val * ∑ b : Fin 2, (-1 : ℝ) ^ b.val *
        g a (a.succAbove b) (a.succAbove (b.succAbove 0)) := by
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := 0)).symm, Fintype.sum_prod_type,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : (Equiv.Perm.decomposeFin'Symm a (Equiv.Perm.decomposeFin'Symm b 1)) 1 =
        a.succAbove b := (Equiv.Perm.decomposeFin'Symm_succ a _ 0).trans
      (congr_arg a.succAbove (Equiv.Perm.decomposeFin'Symm_zero b 1))
    have h2 : (Equiv.Perm.decomposeFin'Symm a (Equiv.Perm.decomposeFin'Symm b 1)) 2 =
        a.succAbove (b.succAbove 0) := (Equiv.Perm.decomposeFin'Symm_succ a _ 1).trans
      (congr_arg a.succAbove (Equiv.Perm.decomposeFin'Symm_succ b 1 0))
    simp only [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Equiv.Perm.decomposeFin'_symm,
      Equiv.Perm.decomposeFin'Symm_zero, h1, h2, Equiv.Perm.sign_decomposeFin'Symm, map_one,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_one, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  simp_rw [Equiv.Perm.decomposeFin'_symm, h2]; rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_two]; norm_num [Fin.succAbove, Fin.lt_def, Fin.ext_iff]; ring

theorem darbouxCSForm_one (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    darbouxCSForm 1 B hB = darbouxCS3Form B hB := by
  ext x : 1
  rw [darbouxCSForm_def, darbouxCS3Form_def, darbouxKPLagrangian3Form_def, ← map_smul,
    miwaSeriesCLM_eq_iff_antisymm_eq]; intro idx
  have hL (τ : Equiv.Perm (Fin 3)) : darbouxCSLp 1 B hB x (idx ∘ τ) =
      B (idx (τ 0)) (idx (τ 2)) x * partialXi (idx (τ 1)) (B (idx (τ 2)) (idx (τ 0))) x -
        ((2 : ℝ) / 3) * (B (idx (τ 0)) (idx (τ 2)) x * B (idx (τ 2)) (idx (τ 1)) x *
          B (idx (τ 1)) (idx (τ 0)) x) := by
    let eB : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b, invFun := fun w ↦ w 0
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ funext fun r ↦ by rw [Subsingleton.elim r 0] }
    rw [darbouxCSLp_apply, ← Equiv.sum_comp eB, Fintype.sum_bool]
    have hc0 : (Finset.univ.filter fun _ : Fin 1 ↦ (false : Bool) = true).card = 0 := by simp
    have hc1 : (Finset.univ.filter fun _ : Fin 1 ↦ (true : Bool) = true).card = 1 := by simp
    dsimp only [eB, Equiv.coe_fn_mk, Function.comp_apply]; rw [hc0, hc1]
    simp only [Fin.prod_univ_one, Fin.val_zero, mul_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      ↓reduceIte, show (⟨2 * (1 % (1 + 1)), by omega⟩ : Fin 3) = 2 from rfl,
      show (⟨2 * ((0 + 2) % (1 + 1)), by omega⟩ : Fin 3) = 0 from rfl]; norm_num; ring
  simp_rw [hL, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, darbouxKPLagrangianLp_apply,
    Function.comp_apply]
  rw [sum_perm_fin3_sign fun a b c ↦ B (idx a) (idx c) x * partialXi (idx b) (B (idx c) (idx a)) x -
      ((2 : ℝ) / 3) * (B (idx a) (idx c) x * B (idx c) (idx b) x * B (idx b) (idx a) x),
    sum_perm_fin3_sign fun a b c ↦
      (1 / 3 : ℝ) * darbouxKPLagrangianComp B (idx a) (idx b) (idx c) x]
  simp only [darbouxKPLagrangianComp_def]; ring

private noncomputable def curvPowKernel (B : ι → ι → MiwaSpace ι → ℝ) (lam : ℝ)
    (x : MiwaSpace ι) {m : ℕ} (e : Fin m ↪ ι) (k : ℕ) (α : Fin (2 * (k + 1)) → Fin m)
    (a b : Fin m) : ℝ :=
  if α 1 = a then ∏ s : Fin (k + 1),
    deformedCurvComp B lam (e (α ⟨2 * s.val, by omega⟩)) (e (α ⟨2 * s.val + 1, by omega⟩))
      (e (if h : s.val < k then α ⟨2 * s.val + 3, by omega⟩ else b)) x
  else 0
private lemma matrixOnRange_wedgePowMat_deformedCurvature {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hB : ∀ i j, DifferentiableAt ℝ (B i j) x) (lam : ℝ) (k : ℕ) :
    MatrixOnRange e (wedgePowMat (deformedCurvature (restrictedConn e B) lam) (k + 1)) x
      (curvPowKernel B lam x e k) := by
  induction k with
  | zero =>
    rw [wedgePowMat_one]; intro a b; rw [matrixOnRange_deformedCurvature e hB lam a b]
    exact Finset.sum_congr rfl fun α _ ↦
      congr_arg (· • _) (by by_cases h1 : α 1 = a <;> simp [curvPowKernel, h1])
  | succ k ih =>
    have hstep := matrixOnRange_wedgeMat (1 : Fin 2) (fun β a b h ↦ by simp [h]) ih
      (matrixOnRange_deformedCurvature e hB lam)
    intro a b; rw [wedgePowMat_succ, hstep a b]
    refine Finset.sum_congr rfl fun γ _ ↦ congr_arg (· • _) ?_
    have h1' : γ (Fin.castAdd 2 1) = γ 1 := congrArg γ (Fin.ext (by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1)),
        Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1) + 2)]))
    by_cases h1 : γ 1 = a
    · simp only [curvPowKernel, Function.comp_apply, h1'.trans h1, h1, ↓reduceIte]
      symm; rw [Fin.prod_univ_castSucc]; symm; congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hlt : (s.castSucc).val < k + 1 := s.isLt
        rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs with hs
        · rfl
        · exact congrArg (fun j ↦ deformedCurvComp B lam _ _ (e (γ j)) x)
            (Fin.ext (by simp; omega))
      · have hnl : ¬(Fin.last (k + 1)).val < k + 1 := by simp
        rw [dite_eq_right_of_eq_false (eq_false hnl)]
        rw [show Fin.natAdd (2 * (k + 1)) (0 : Fin 2) = ⟨2 * (Fin.last (k + 1)).val, by simp⟩ from
            Fin.ext (by simp),
          show Fin.natAdd (2 * (k + 1)) (1 : Fin 2) = ⟨2 * (Fin.last (k + 1)).val + 1, by simp⟩
            from Fin.ext (by simp)]
    · have hne : γ (Fin.castAdd 2 1) ≠ a := fun h ↦ h1 (h1'.symm.trans h)
      simp only [curvPowKernel, Function.comp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

private lemma trForm_wedgeMat_restrictedConn_wedgePowMat_eq {m : ℕ} [DecidableEq ι]
    (e : Fin m ↪ ι) (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) (lam : ℝ) (v : Fin (2 * n + 1) → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat (restrictedConn e B)
        (wedgePowMat (deformedCurvature (restrictedConn e B) lam) n))) x v =
    ∑ α : Fin (2 * n + 1) → Fin m,
      (B (e (α 0)) (e (α (csColIdx n 0))) x *
        ∏ r : Fin n, deformedCurvComp B lam (e (α ⟨2 * r.val + 1, by omega⟩))
          (e (α ⟨2 * r.val + 2, by omega⟩)) (e (α (csColIdx n r.succ))) x) *
      dXiWedge (2 * n + 1) (e ∘ α) x v := by
  have hdiff i j : DifferentiableAt ℝ (B i j) x :=
    ((hB.contDiff i j).differentiable (by simp)).differentiableAt
  cases n with
  | zero =>
    simp only [wedgePowMat_zero, wedgeMat_oneMat, castDiffForm_rfl, Fin.prod_univ_zero, mul_one]
    rw [trForm_of_matrixOnRange (0 : Fin 1) (fun α a b h ↦ by simp [h])
      (matrixOnRange_restrictedConn e B x) v hv]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [csColIdx]
  | succ k =>
    let c := Fin.cast (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)
    have hcomp := matrixOnRange_wedgeMat (1 : Fin (2 * (k + 1)))
      (fun β a b h ↦ by simp [curvPowKernel, h]) (matrixOnRange_restrictedConn e B x)
      (matrixOnRange_wedgePowMat_deformedCurvature e hdiff lam k)
    rw [castDiffForm_apply, trForm_of_matrixOnRange (0 : Fin (1 + 2 * (k + 1)))
      (fun α a b h ↦ by simp [show (Fin.castAdd (2 * (k + 1)) (0 : Fin 1) :
        Fin (1 + 2 * (k + 1))) = 0 from Fin.ext rfl, h]) hcomp (v ∘ c) (fun r ↦ hv _)]
    let eCast : (Fin (2 * (k + 1) + 1) → Fin m) ≃ (Fin (1 + 2 * (k + 1)) → Fin m) :=
      { toFun := (· ∘ c), invFun := (· ∘ Fin.cast (by omega)), left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp eCast]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [eCast, Equiv.coe_fn_mk]
    rw [dXiWedge_cast (show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by omega)]
    have ha {i : Fin (1 + 2 * (k + 1))} {j : Fin (2 * (k + 1) + 1)} (h : i.val = j.val) :
        α (c i) = α j := congrArg α (Fin.ext h)
    simp only [Function.comp_apply, curvPowKernel, ha (show (Fin.castAdd (2 * (k + 1)) 0).val =
      (0 : Fin (2 * (k + 1) + 1)).val from rfl), ha (show (0 : Fin (1 + 2 * (k + 1))).val =
      (0 : Fin (2 * (k + 1) + 1)).val from rfl), ha (show (Fin.natAdd 1
      (1 : Fin (2 * (k + 1)))).val = (csColIdx (k + 1) 0).val by
      simp [csColIdx, Nat.mod_eq_of_lt (by omega : 1 < k + 2),
        Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1))]), ↓reduceIte]
    congr 2; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [ha (show (Fin.natAdd 1 ⟨2 * r.val, by omega⟩).val =
        (⟨2 * r.val + 1, by omega⟩ : Fin (2 * (k + 1) + 1)).val by simp; omega),
      ha (show (Fin.natAdd 1 ⟨2 * r.val + 1, by omega⟩).val =
        (⟨2 * r.val + 2, by omega⟩ : Fin (2 * (k + 1) + 1)).val by simp; omega)]
    split_ifs with hr
    · rw [ha (show (Fin.natAdd 1 ⟨2 * r.val + 3, by omega⟩).val = (csColIdx (k + 1) r.succ).val by
        simp [csColIdx, Nat.mod_eq_of_lt (by omega : r.val + 2 < k + 2)]; omega)]
    · rw [show (0 : Fin (2 * (k + 1) + 1)) = csColIdx (k + 1) r.succ from
        Fin.ext (by simp [csColIdx, show r.val + 2 = k + 2 by omega])]

private lemma continuous_wedgePowMat_deformedCurvature {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (A : MatrixDiffForm E m 1) (x : E) :
    ∀ k a b, Continuous fun lam : ℝ ↦ wedgePowMat (deformedCurvature A lam) k a b x
  | 0, _, _ => by simp only [Nat.mul_zero, wedgePowMat_zero, oneMat_apply]; exact continuous_const
  | k + 1, a, b => by
    simp only [wedgePowMat_succ, wedgeMat_apply, wedge_def, ← pairedWedgeCLM_apply]
    refine continuous_finsetSum Finset.univ fun r _ ↦
      ((pairedWedgeCLM (E := E) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
        (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp
          (continuous_wedgePowMat_deformedCurvature A x k a r)).clm_apply
        (by simp only [deformedCurvature_apply]
            exact (continuous_id.smul continuous_const).add
              ((continuous_pow 2).smul continuous_const))
private lemma continuous_castDiffForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) {φ : ℝ → E → E [⋀^Fin k₁]→L[ℝ] ℝ} {x : E}
    (hφ : Continuous fun lam ↦ φ lam x) : Continuous fun lam ↦ castDiffForm h (φ lam) x := by
  subst h; simpa only [castDiffForm_rfl] using hφ

/-- On vectors supported in `Finset.image e Finset.univ`, `darbouxCSForm n B hB` agrees with
`chernSimonsForm n (restrictedConn e B)`. -/
theorem darbouxCSForm_eq_chernSimonsForm_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι) (n : ℕ)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (x : MiwaSpace ι)
    (v : Fin (2 * n + 1) → MiwaSpace ι) (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    darbouxCSForm n B hB x v = chernSimonsForm n (restrictedConn e B) x v := by
  have hcont : Continuous fun lam : ℝ ↦ castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat (restrictedConn e B)
        (wedgePowMat (deformedCurvature (restrictedConn e B) lam) n))) x :=
    continuous_castDiffForm (by omega) <| by
      simp_rw [trForm_apply, wedgeMat_apply, wedge_def, ← pairedWedgeCLM_apply]
      exact continuous_finsetSum Finset.univ fun a _ ↦ continuous_finsetSum Finset.univ fun r _ ↦
        ((pairedWedgeCLM (E := MiwaSpace ι) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ) (k := 1) (l := 2 * n)
          (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp continuous_const).clm_apply
          (continuous_wedgePowMat_deformedCurvature (restrictedConn e B) x n r a)
  have heval : (∫ lam in (0 : ℝ)..1, castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat (restrictedConn e B)
        (wedgePowMat (deformedCurvature (restrictedConn e B) lam) n))) x) v =
      ∫ lam in (0 : ℝ)..1, castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat (restrictedConn e B)
          (wedgePowMat (deformedCurvature (restrictedConn e B) lam) n))) x v :=
    ((ContinuousAlternatingMap.apply ℝ (MiwaSpace ι) ℝ v).intervalIntegral_comp_comm
      (hcont.intervalIntegrable 0 1)).symm
  let g (b : Bool) (r : Fin n) (α : Fin (2 * n + 1) → Fin m) : ℝ :=
    if b then -(B (e (α ⟨2 * r.val + 2, by omega⟩)) (e (α ⟨2 * r.val + 1, by omega⟩)) x *
        B (e (α ⟨2 * r.val + 1, by omega⟩)) (e (α (csColIdx n r.succ))) x)
    else partialXi (e (α ⟨2 * r.val + 1, by omega⟩))
      (B (e (α ⟨2 * r.val + 2, by omega⟩)) (e (α (csColIdx n r.succ)))) x
  have hfun : (fun lam : ℝ ↦ castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
      (trForm (wedgeMat (restrictedConn e B)
        (wedgePowMat (deformedCurvature (restrictedConn e B) lam) n))) x v) =
      fun lam : ℝ ↦ ∑ w : Fin n → Bool,
        lam ^ (n + (Finset.univ.filter fun r : Fin n ↦ w r = true).card) *
          ∑ α : Fin (2 * n + 1) → Fin m, (B (e (α 0)) (e (α (csColIdx n 0))) x *
            ∏ r : Fin n, g (w r) r α) * dXiWedge (2 * n + 1) (e ∘ α) x v := by
    ext lam; rw [trForm_wedgeMat_restrictedConn_wedgePowMat_eq e n B hB x lam v hv]
    have hidx (α : Fin (2 * n + 1) → Fin m) :
        (∏ r : Fin n, deformedCurvComp B lam (e (α ⟨2 * r.val + 1, by omega⟩))
          (e (α ⟨2 * r.val + 2, by omega⟩)) (e (α (csColIdx n r.succ))) x) =
        ∑ w : Fin n → Bool, lam ^ (n + (Finset.univ.filter fun r : Fin n ↦ w r = true).card) *
          ∏ r : Fin n, g (w r) r α := by
      have hbin (r : Fin n) : deformedCurvComp B lam (e (α ⟨2 * r.val + 1, by omega⟩))
          (e (α ⟨2 * r.val + 2, by omega⟩)) (e (α (csColIdx n r.succ))) x =
          ∑ b : Bool, (if b then lam ^ 2 else lam) * g b r α := by
        rw [Fintype.sum_bool]; simp only [deformedCurvComp, g, Bool.false_eq_true, ↓reduceIte]; ring
      simp_rw [hbin, Fintype.prod_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.prod_mul_distrib, show (∏ r : Fin n, if w r then lam ^ 2 else lam) =
          ∏ r : Fin n, lam ^ (1 + if w r = true then 1 else 0) from
          Finset.prod_congr rfl fun r _ ↦ by cases w r <;> simp,
        Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.card_filter]
    simp_rw [hidx, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [chernSimonsForm_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul, heval, hfun,
    intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (Continuous.fun_mul (continuous_pow _) continuous_const).intervalIntegrable 0 1),
    Finset.mul_sum, darbouxCSForm_def, miwaSeriesCLM_apply_of_range e _ x v hv]
  simp_rw [darbouxCSLp_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, integral_pow, one_pow, zero_pow (by positivity),
    sub_zero, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [g, Function.comp_apply, csColIdx, Fin.val_zero, zero_add, Fin.val_succ]
    push_cast; ring

theorem chernSimonsForm_one_restrictedConn_eq_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (x : MiwaSpace ι)
    (v : Fin 3 → MiwaSpace ι) (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    chernSimonsForm 1 (restrictedConn e B) x v = darbouxCS3Form B hB x v :=
  (darbouxCSForm_eq_chernSimonsForm_of_subset e 1 B hB x v hv).symm.trans
    (congrArg (fun f ↦ f x v) (darbouxCSForm_one B hB))

theorem chernSimonsForm_one_restrictedConn_eq {m : ℕ} (e : Fin m ≃ ι)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    chernSimonsForm 1 (restrictedConn e.toEmbedding B) = darbouxCS3Form B hB := by
  classical
  ext x v; exact chernSimonsForm_one_restrictedConn_eq_of_subset e.toEmbedding B hB x v fun _ i _ ↦
    Finset.mem_image.mpr ⟨e.symm i, Finset.mem_univ _, by simp⟩
end DarbouxChernSimonsForms

section DarbouxTrCurvPowAndClosure
variable {ι : Type*}

/-- `\ell^\infty` coefficient family for `\mathrm{Tr}(\boldsymbol{F}_B^{\wedge m})`. -/
noncomputable def darbouxTrCurvPowLp (m : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : BoundedFamily (Fin (2 * m) → ι) :=
  ∏ r : Fin m,
    (let drv : Fin (2 * m) := ⟨2 * r.val, by omega⟩
     let row : Fin (2 * m) := ⟨2 * r.val + 1, by omega⟩
     let col : Fin (2 * m) := ⟨2 * ((r.val + 1) % m) + 1,
       by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩
     boundedFamilyPrecompCLM (fun idx : Fin (2 * m) → ι ↦
       (idx drv, idx row, idx col)) (hB.partialLpLift x) -
     boundedFamilyPrecompCLM (fun idx : Fin (2 * m) → ι ↦ (idx row, idx drv)) (hB.lpLift x) *
     boundedFamilyPrecompCLM (fun idx : Fin (2 * m) → ι ↦ (idx drv, idx col)) (hB.lpLift x))
@[simp] theorem darbouxTrCurvPowLp_apply (m : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (idx : Fin (2 * m) → ι) :
    darbouxTrCurvPowLp m B hB x idx = ∏ r : Fin m,
      darbouxResidual B (idx ⟨2 * r.val, by omega⟩) (idx ⟨2 * r.val + 1, by omega⟩)
        (idx ⟨2 * ((r.val + 1) % m) + 1,
          by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩) x := by
  simp only [darbouxTrCurvPowLp, bf_prod_apply, lp.coeFn_sub, Pi.sub_apply,
    boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply, hB.partialLpLift_apply, hB.lpLift_apply,
    darbouxResidual_def]
theorem contDiff_darbouxTrCurvPowLp (m : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ (darbouxTrCurvPowLp m B hB) :=
  contDiff_prod fun _ _ ↦ (contDiff_precompPartialLp _ hB).sub
    ((contDiff_precompLp _ hB).mul (contDiff_precompLp _ hB))

/-- Infinite-dimensional Chern-Simons `2m`-form `\mathrm{Tr}(\boldsymbol{F}_B^{\wedge m})`. -/
noncomputable def darbouxTrCurvPowForm (m : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin (2 * m)]→L[ℝ] ℝ :=
  miwaSeriesCLM (2 * m) (darbouxTrCurvPowLp m B hB x)
theorem darbouxTrCurvPowForm_def (m : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) :
    darbouxTrCurvPowForm m B hB x = miwaSeriesCLM (2 * m) (darbouxTrCurvPowLp m B hB x) := by rfl
theorem contDiff_darbouxTrCurvPowForm (m : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ (darbouxTrCurvPowForm m B hB) :=
  (miwaSeriesCLM (2 * m)).contDiff.comp (contDiff_darbouxTrCurvPowLp m B hB)

theorem darbouxTrCurvPowForm_eq_trForm_of_subset [DecidableEq ι] {dim : ℕ} (e : Fin dim ↪ ι)
    (m : ℕ) (hm : 1 ≤ m) (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (x : MiwaSpace ι) (v : Fin (2 * m) → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    darbouxTrCurvPowForm m B hB x v =
      trForm (wedgePowMat (curvatureForm (restrictedConn e B)) m) x v := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hM := matrixOnRange_wedgePowMat_deformedCurvature e
    (fun i j ↦ ((hB.contDiff i j).differentiable (by simp)).differentiableAt (x := x)) 1 k
  rw [deformedCurvature_one] at hM
  rw [trForm_of_matrixOnRange (1 : Fin (2 * (k + 1))) (fun α a b h ↦ by simp [curvPowKernel, h])
      hM v hv, darbouxTrCurvPowForm_def, miwaSeriesCLM_apply_of_range e _ x v hv]
  refine Finset.sum_congr rfl fun α _ ↦ congr_arg (· * _) ?_
  simp only [curvPowKernel, ↓reduceIte, darbouxTrCurvPowLp_apply, Function.comp_apply]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [deformedCurvComp, one_mul, one_pow, darbouxResidual_def]
  rw [show (if h : r.val < k then α ⟨2 * r.val + 3, by omega⟩ else α 1) =
      α ⟨2 * ((r.val + 1) % k.succ) + 1,
        by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩ from by
    split_ifs with hr
    · exact congrArg α (Fin.ext (by
        simp [Nat.mod_eq_of_lt (by omega : r.val + 1 < k + 1)]; omega))
    · exact congrArg α (Fin.ext (by
        simp [show r.val + 1 = k + 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1))]))]

/-- General exterior derivative identity:
`\mathrm{d}\mathsf{L}^{(2n+1)} = \mathrm{Tr}(\boldsymbol{F}_B^{\wedge (n+1)})`. -/
theorem extDeriv_darbouxCSForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) :
    extDeriv (darbouxCSForm n B hB) = darbouxTrCurvPowForm (n + 1) B hB := by
  classical
  ext x v
  let S : Finset ι := Finset.univ.biUnion fun r : Fin (2 * n + 2) ↦ (v r).support
  let e : Fin S.card ↪ ι := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hvS (r : Fin (2 * n + 2)) : (v r).support ⊆ Finset.image e Finset.univ := by
    rw [show Finset.image e Finset.univ = S from by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, e,
        Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (S.equivFin.symm r).prop, fun hi ↦ ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩]
    exact Finset.subset_biUnion_of_mem (fun m ↦ (v m).support) (Finset.mem_univ r)
  have hswap : extDeriv (darbouxCSForm n B hB) x v =
      extDeriv (chernSimonsForm n (restrictedConn e B)) x v := by
    rw [extDeriv_apply ((contDiff_darbouxCSForm n B hB).differentiable
        (by simp)).differentiableAt v,
      extDeriv_apply (((hB.isSmoothMatrixForm_restrictedConn e).contDiff_chernSimonsForm
        n).differentiable (by simp)).differentiableAt v]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show (fun y ↦ darbouxCSForm n B hB y (i.removeNth v)) =
          fun y ↦ chernSimonsForm n (restrictedConn e B) y (i.removeNth v) from
        funext fun y ↦ darbouxCSForm_eq_chernSimonsForm_of_subset e n B hB y (i.removeNth v)
          fun r ↦ hvS (i.succAbove r)]
  rw [hswap, extDeriv_chernSimonsForm (hB.isSmoothMatrixForm_restrictedConn e) n,
    ← darbouxTrCurvPowForm_eq_trForm_of_subset e (n + 1) (Nat.succ_pos n) B hB x v hvS]

theorem extDeriv_darbouxCS3Form (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    extDeriv (darbouxCS3Form B hB) = darbouxTrCurvPowForm 2 B hB := by
  rw [← darbouxCSForm_one B hB]; exact extDeriv_darbouxCSForm 1 B hB

private lemma miwaSeriesCLM_eq_zero_of_injective {k : ℕ} (u : BoundedFamily (Fin k → ι))
    (hu : ∀ idx : Fin k → ι, Function.Injective idx → u idx = 0) : miwaSeriesCLM k u = 0 := by
  classical
  ext v
  rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset u 0 v
    (Finset.univ.biUnion fun r : Fin k ↦ (v r).support)
    (fun r ↦ Finset.subset_biUnion_of_mem (fun a ↦ (v a).support) (Finset.mem_univ r)),
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    by_cases hinj : Function.Injective idx
    · rw [hu idx hinj, zero_mul]
    · rw [dXiWedge_eq_zero_of_not_injective hinj 0]; simp

theorem darbouxTrCurvPowForm_eq_zero_of_isDarbouxKPSolution {B : ι → ι → MiwaSpace ι → ℝ}
    (hSol : IsDarbouxKPSolution B) (hB : IsUniformlySmoothField B) {m : ℕ} (hm : 2 ≤ m) :
    darbouxTrCurvPowForm m B hB = 0 := by
  ext x : 1
  refine miwaSeriesCLM_eq_zero_of_injective (darbouxTrCurvPowLp m B hB x) fun idx hinj ↦ ?_
  rw [darbouxTrCurvPowLp_apply]; refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) ?_
  have hne (a b : Fin (2 * m)) (hab : a.val ≠ b.val) : idx a ≠ idx b :=
    fun h ↦ hab (congrArg Fin.val (hinj h))
  have hmod : (0 + 1) % m = 1 := Nat.mod_eq_of_lt hm
  exact hSol.darbouxResidual_eq_zero x
    (hne _ _ (by simp [hmod])) (hne _ _ (by simp [hmod])).symm (hne _ _ (by simp)).symm

theorem extDeriv_darbouxCSForm_eq_zero_of_isDarbouxKPSolution {B : ι → ι → MiwaSpace ι → ℝ}
    (hSol : IsDarbouxKPSolution B) (hB : IsUniformlySmoothField B) {n : ℕ} (hn : 1 ≤ n) :
    extDeriv (darbouxCSForm n B hB) = 0 := by
  rw [extDeriv_darbouxCSForm]
  exact darbouxTrCurvPowForm_eq_zero_of_isDarbouxKPSolution hSol hB (by omega)

private lemma hasDerivAt_quad_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v₀ v₁ v₂ : V) : HasDerivAt (fun t : ℝ ↦ v₀ + t • v₁ + (t ^ 2) • v₂) v₁ 0 := by
  convert ((hasDerivAt_const (0 : ℝ) v₀).add ((hasDerivAt_id (0 : ℝ)).smul_const v₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const v₂) using 1 <;> [ (ext t; simp); simp ]

private lemma darbouxResidual_add_mul {B η : ι → ι → MiwaSpace ι → ℝ}
    (hB : ∀ i j, ContDiff ℝ ∞ (B i j)) (hη : ∀ i j, ContDiff ℝ ∞ (η i j))
    (a b c : ι) (x : MiwaSpace ι) (t : ℝ) :
    darbouxResidual (fun i j y ↦ B i j y + t * η i j y) a b c x =
      darbouxResidual B a b c x +
        t * (partialXi a (η b c) x - B b a x * η a c x - η b a x * B a c x) -
        t ^ 2 * (η b a x * η a c x) := by
  have hd1 := ((hB b c).differentiable (by simp)).differentiableAt (x := x)
  have hd2 := ((hη b c).differentiable (by simp)).differentiableAt (x := x)
  rw [darbouxResidual_def, partialXi_add hd1 (hd2.const_mul t), partialXi_smul hd2 t,
    darbouxResidual_def]; ring

/-- Section 1 (line 255) criticality condition `\delta\mathrm{d}\mathsf{L} = 0` on any
uniformly smooth Darboux-KP solution `B` under uniformly smooth variations `\eta`. -/
theorem variation_extDeriv_darbouxKPLagrangian3Form_eq_zero
    {B η : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B)
    (hB : IsUniformlySmoothField B) (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    HasDerivAt (fun t : ℝ ↦ extDeriv (darbouxKPLagrangian3Form
      (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t))) x) 0 0 := by
  let p (F : ι → ι → MiwaSpace ι → ℝ) (hF : IsUniformlySmoothField F) (a b c : Fin 4) :=
    boundedFamilyPrecompCLM (fun idx : Fin 4 → ι ↦ (idx a, idx b, idx c)) (hF.partialLpLift x)
  let q (F : ι → ι → MiwaSpace ι → ℝ) (hF : IsUniformlySmoothField F) (a b : Fin 4) :=
    boundedFamilyPrecompCLM (fun idx : Fin 4 → ι ↦ (idx a, idx b)) (hF.lpLift x)
  let R₀ := p B hB 0 1 3 - q B hB 1 0 * q B hB 0 3
  let R₁ := p η hη 0 1 3 - q B hB 1 0 * q η hη 0 3 - q η hη 1 0 * q B hB 0 3
  let S₀ := p B hB 2 3 1 - q B hB 3 2 * q B hB 2 1
  let S₁ := p η hη 2 3 1 - q B hB 3 2 * q η hη 2 1 - q η hη 3 2 * q B hB 2 1
  have hpoly (t : ℝ) : darbouxTrCurvPowLp 2 (fun i j y ↦ B i j y + t * η i j y)
      (hB.add (hη.smul t)) x =
      (R₀ + t • R₁ + (t ^ 2) • -(q η hη 1 0 * q η hη 0 3)) *
        (S₀ + t • S₁ + (t ^ 2) • -(q η hη 3 2 * q η hη 2 1)) := by
    ext idx; rw [darbouxTrCurvPowLp_apply, Fin.prod_univ_two]
    have h0 (h) : (⟨0, h⟩ : Fin 4) = 0 := rfl; have h1 (h) : (⟨1, h⟩ : Fin 4) = 1 := rfl
    have h2 (h) : (⟨2, h⟩ : Fin 4) = 2 := rfl; have h3 (h) : (⟨3, h⟩ : Fin 4) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Nat.mod_self, Nat.one_mod,
      h0, h1, h2, h3, darbouxResidual_add_mul hB.contDiff hη.contDiff, boundedFamily_mul_apply,
      lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, boundedFamilyPrecompCLM_apply, hB.lpLift_apply,
      hB.partialLpLift_apply, hη.lpLift_apply, hη.partialLpLift_apply, p, q, R₀, R₁, S₀, S₁,
      darbouxResidual_def]; ring
  have hRS := (hasDerivAt_quad_zero R₀ R₁ (-(q η hη 1 0 * q η hη 0 3))).mul
    (hasDerivAt_quad_zero S₀ S₁ (-(q η hη 3 2 * q η hη 2 1)))
  simp only [zero_smul, zero_pow two_ne_zero, add_zero] at hRS
  have hL : ((3 : ℝ) • miwaSeriesCLM 4) (R₁ * S₀ + R₀ * S₁) = 0 := by
    rw [_root_.smul_apply, miwaSeriesCLM_eq_zero_of_injective _ (fun idx hinj ↦ ?_), smul_zero]
    have hZ (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
        darbouxResidual B (idx c) (idx a) (idx b) x = 0 :=
      hSol.darbouxResidual_eq_zero x (fun h ↦ hab (hinj h)) (fun h ↦ hbc (hinj h))
        (fun h ↦ hac (hinj h))
    have hR0 : R₀ idx = 0 := by
      simpa only [R₀, p, q, lp.coeFn_sub, Pi.sub_apply, boundedFamily_mul_apply,
        boundedFamilyPrecompCLM_apply, hB.partialLpLift_apply, hB.lpLift_apply,
        ← darbouxResidual_def] using hZ 1 3 0 (by decide) (by decide) (by decide)
    have hS0 : S₀ idx = 0 := by
      simpa only [S₀, p, q, lp.coeFn_sub, Pi.sub_apply, boundedFamily_mul_apply,
        boundedFamilyPrecompCLM_apply, hB.partialLpLift_apply, hB.lpLift_apply,
        ← darbouxResidual_def] using hZ 3 1 2 (by decide) (by decide) (by decide)
    rw [lp.coeFn_add, Pi.add_apply, boundedFamily_mul_apply, boundedFamily_mul_apply, hR0, hS0,
      mul_zero, zero_mul, add_zero]
  have hcomp := (((3 : ℝ) • miwaSeriesCLM 4).hasFDerivAt.comp_hasDerivAt 0 hRS)
  rw [hL] at hcomp; convert hcomp using 1; ext t : 1
  rw [show darbouxKPLagrangian3Form (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) =
      (3 : ℝ) • darbouxCS3Form (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) from
      by ext y w; simp [darbouxCS3Form_def],
    extDeriv_smul (3 : ℝ), extDeriv_darbouxCS3Form, darbouxTrCurvPowForm_def, hpoly t]; rfl
end DarbouxTrCurvPowAndClosure

end Papers.arxiv_2305_03182
