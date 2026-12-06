module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09881.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Constrained LASSO Benchmark and Non-Vacuity Witnesses (`arXiv:2303.09881v2`)

Formalizes the bound-constrained LASSO benchmark problem from Section 4.3 of Kreimeier, Pokutta,
Walther, and Woodstock, *On a Frank-Wolfe Approach for Abs-smooth Functions*
(`arXiv:2303.09881v2`), together with non-degenerate intended-domain ASFW sequence witnesses.

## Main declarations

- `Papers.arxiv_2303_09881.lassoFun`, `Papers.arxiv_2303_09881.lassoForm`,
  `Papers.arxiv_2303_09881.lassoForm_switchVec`, `Papers.arxiv_2303_09881.lassoForm_eval`,
  `Papers.arxiv_2303_09881.isAbsSmooth_lassoFun`,
  `Papers.arxiv_2303_09881.lassoAbsLinearize`,
  `Papers.arxiv_2303_09881.lassoForm_absLinearize`,
  `Papers.arxiv_2303_09881.convexOn_lassoAbsLinearize`,
  `Papers.arxiv_2303_09881.convexOn_lassoForm_absLinearize`:
  Section 4.3 constrained LASSO problem, its explicit abs-smooth form, and convexity of its
  incremental abs-linearization for `0 ≤ ρ`.
- `Papers.arxiv_2303_09881.boxConstraint`,
  `Papers.arxiv_2303_09881.nonempty_boxConstraint`,
  `Papers.arxiv_2303_09881.convex_boxConstraint`,
  `Papers.arxiv_2303_09881.isCompact_boxConstraint`,
  `Papers.arxiv_2303_09881.exists_asfwSequence_of_compact_convex`,
  `Papers.arxiv_2303_09881.exists_nondegenerate_lasso_asfwSequence`:
  intended-domain non-vacuity sanity checks on compact convex boxes with `α_t = 1 / √(1 + t)`.

## Source correspondence

Corresponds to `arXiv:2303.09881v2`:
- Section 4.3 (constrained LASSO): `lassoFun`, `lassoForm`, `lassoForm_switchVec`,
  `lassoForm_eval`, `isAbsSmooth_lassoFun`, `lassoAbsLinearize`, `lassoForm_absLinearize`,
  `convexOn_lassoAbsLinearize`, `convexOn_lassoForm_absLinearize`, `boxConstraint`,
  `nonempty_boxConstraint`, `convex_boxConstraint`, `isCompact_boxConstraint`,
  `exists_asfwSequence_of_compact_convex`, `exists_nondegenerate_lasso_asfwSequence`.
-/

public section

open Filter Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### Private algebraic and smoothness helpers -/

section Helpers

private lemma convexOn_abs_affine {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ |inner ℝ a x + c|) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  change |inner ℝ a (u • x + v • y) + c| ≤
    u * |inner ℝ a x + c| + v * |inner ℝ a y + c|
  have hlin : inner ℝ a (u • x + v • y) + c =
      u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      u * inner ℝ a x + v * inner ℝ a y + c
        = u * inner ℝ a x + v * inner ℝ a y + (u + v) * c := by rw [huv, one_mul]
      _ = u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by ring
  rw [hlin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]

private lemma convexOn_affine {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ a x + c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  change inner ℝ a (u • x + v • y) + c ≤
    u * (inner ℝ a x + c) + v * (inner ℝ a y + c)
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  refine le_of_eq ?_
  calc
    u * inner ℝ a x + v * inner ℝ a y + c
      = u * inner ℝ a x + v * inner ℝ a y + (u + v) * c := by rw [huv, one_mul]
    _ = u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by ring

private lemma contDiff_coord {d n : ℕ} (i : Fin n) :
    ContDiff ℝ d (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma sum_ite_ofLp_apply {m : ℕ} (g : Fin m → ℝ) (j : Fin m) :
    (∑ k : Fin m, WithLp.toLp 2 (fun l : Fin m ↦ if l = k then g k else 0)).ofLp j = g j := by
  suffices h : ∀ s : Finset (Fin m),
      (∑ k ∈ s, WithLp.toLp 2 (fun l : Fin m ↦ if l = k then g k else 0)).ofLp j =
        ∑ k ∈ s, if j = k then g k else 0 by
    rw [h Finset.univ, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      exact ite_eq_right_iff.mpr fun hjk ↦ absurd hjk.symm hkj
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.toLp_apply, ih]

private lemma contDiff_toLp_of_coord {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {d m : ℕ} {f : Fin m → α → ℝ} (hf : ∀ k : Fin m, ContDiff ℝ d (f k)) :
    ContDiff ℝ d (fun p : α ↦ WithLp.toLp 2 (fun k : Fin m ↦ f k p)) := by
  let L : Fin m → (ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := fun k ↦
    { toFun := fun r ↦ WithLp.toLp 2 (fun j : Fin m ↦ if j = k then r else 0)
      map_add' := fun u v ↦ by
        ext j
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u ↦ by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hsum :
      (fun p : α ↦ WithLp.toLp 2 (fun k : Fin m ↦ f k p)) =
      fun p ↦ ∑ k : Fin m, (L k).toContinuousLinearMap (f k p) := by
    ext p j
    exact (sum_ite_ofLp_apply (fun k ↦ f k p) j).symm
  rw [hsum]
  exact ContDiff.sum fun k _ ↦ (L k).toContinuousLinearMap.contDiff.comp (hf k)

private lemma sum_eq_sum_single_euclid {n : ℕ} (dx : EuclideanSpace ℝ (Fin n)) :
    dx = ∑ j : Fin n, dx j • EuclideanSpace.single j 1 := by
  ext i
  have hsmul : ∀ j : Fin n,
      (dx j • EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)) =
        WithLp.toLp 2 (fun l : Fin n ↦ if l = j then dx j else 0) := by
    intro j
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [PiLp.single_apply]
    split_ifs <;> ring
  simp_rw [hsmul]
  exact (sum_ite_ofLp_apply dx.ofLp i).symm

end Helpers

/-! ### Section 4.3: Constrained LASSO objective, abs-smooth form, and abs-linearization -/

section ConstrainedLASSO

/-- The LASSO objective `(1 / 2) * ‖A x - y‖₂² + ρ * ‖x‖₁` (Section 4.3). -/
@[nolint defsWithUnderscore]
noncomputable def lassoFun {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖euclidMulVec A x - y‖ ^ 2 + ρ * ∑ i : Fin n, |x i|

/-- Explicit $C^d$ abs-smooth form on `EuclideanSpace ℝ (Fin n)` with `n + n` switching variables
`z_{inl i} = x_i` and `z_{inr i} = |z_{inl i}|` representing `lassoFun A y ρ`. -/
@[nolint defsWithUnderscore]
noncomputable def lassoForm (d : ℕ) {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (ρ : ℝ) : AbsSmoothForm d n (n + n) where
  switchFun q :=
    WithLp.toLp 2 fun k : Fin (n + n) ↦
      Sum.elim (fun i : Fin n ↦ q.1 i) (fun i : Fin n ↦ q.2.2 (finSumFinEquiv (Sum.inl i)))
        (finSumFinEquiv.symm k)
  outFun q :=
    (1 / 2 : ℝ) * ‖euclidMulVec A q.1 - y‖ ^ 2 +
      ρ * ∑ i : Fin n, q.2 (finSumFinEquiv (Sum.inr i))
  contDiff_switchFun := by
    refine contDiff_toLp_of_coord fun k ↦ ?_
    rcases finSumFinEquiv.symm k with i | i
    · have hfn :
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + n)) ×
            EuclideanSpace ℝ (Fin (n + n)) ↦
            Sum.elim (fun j : Fin n ↦ q.1 j)
              (fun j : Fin n ↦ q.2.2 (finSumFinEquiv (Sum.inl j))) (Sum.inl i)) =
          fun q ↦ q.1 i := rfl
      rw [hfn]
      exact (contDiff_coord i).comp contDiff_fst
    · have hfn :
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + n)) ×
            EuclideanSpace ℝ (Fin (n + n)) ↦
            Sum.elim (fun j : Fin n ↦ q.1 j)
              (fun j : Fin n ↦ q.2.2 (finSumFinEquiv (Sum.inl j))) (Sum.inr i)) =
          fun q ↦ q.2.2 (finSumFinEquiv (Sum.inl i)) := rfl
      rw [hfn]
      exact (contDiff_coord (finSumFinEquiv (Sum.inl i))).comp (contDiff_snd.comp contDiff_snd)
  contDiff_outFun := by
    have haff : ContDiff ℝ d
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + n)) ↦
          euclidMulVec A q.1 - y) :=
      (A.toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_fst).sub contDiff_const
    have hnormSq : ContDiff ℝ d
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + n)) ↦
          ‖euclidMulVec A q.1 - y‖ ^ 2) := by
      have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + n)) ↦
          ‖euclidMulVec A q.1 - y‖ ^ 2) =
          fun q ↦ inner ℝ (euclidMulVec A q.1 - y) (euclidMulVec A q.1 - y) := by
        ext q
        exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact (innerSL ℝ).isBoundedBilinearMap.contDiff.comp (haff.prodMk haff)
    have hsum : ContDiff ℝ d
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + n)) ↦
          ∑ i : Fin n, q.2 (finSumFinEquiv (Sum.inr i))) :=
      ContDiff.sum fun i _ ↦ (contDiff_coord (finSumFinEquiv (Sum.inr i))).comp contDiff_snd
    exact (contDiff_const.mul hnormSq).add (contDiff_const.mul hsum)
  strictLowerTriangular k x z z' w w' h := by
    rcases hk : finSumFinEquiv.symm k with i | i
    · simp only [hk]
      rfl
    · simp only [hk, Sum.elim_inr]
      have hkeq : k = finSumFinEquiv (Sum.inr i) := finSumFinEquiv.symm_apply_eq.mp hk
      have hlt : finSumFinEquiv (Sum.inl i) < k := by
        rw [hkeq]
        have hn : 0 < n := Nat.zero_lt_of_lt i.2
        exact Fin.lt_def.mpr (by simp; omega)
      exact (h (finSumFinEquiv (Sum.inl i)) hlt).2

/-- Explicit switching coordinates of `lassoForm d A y ρ`. -/
theorem lassoForm_switchVec (d : ℕ) {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (lassoForm d A y ρ).switchVec x (finSumFinEquiv (Sum.inl i)) = x i ∧
      (lassoForm d A y ρ).switchVec x (finSumFinEquiv (Sum.inr i)) = |x i| := by
  have hzl : (lassoForm d A y ρ).switchVec x (finSumFinEquiv (Sum.inl i)) = x i := by
    rw [(lassoForm d A y ρ).switchVec_eq x]
    change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hzr : (lassoForm d A y ρ).switchVec x (finSumFinEquiv (Sum.inr i)) = |x i| := by
    rw [(lassoForm d A y ρ).switchVec_eq x]
    change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
    rw [Equiv.symm_apply_apply]
    change |(lassoForm d A y ρ).switchVec x (finSumFinEquiv (Sum.inl i))| = _
    rw [hzl]
  exact ⟨hzl, hzr⟩

/-- Scalar evaluation of `lassoForm d A y ρ` equals `lassoFun A y ρ`. -/
theorem lassoForm_eval (d : ℕ) {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (lassoForm d A y ρ).eval x = lassoFun A y ρ x := by
  rw [AbsSmoothForm.eval_apply]
  change (1 / 2 : ℝ) * ‖euclidMulVec A x - y‖ ^ 2 +
    ρ * ∑ i : Fin n, (lassoForm d A y ρ).switchVec x (finSumFinEquiv (Sum.inr i)) = _
  simp only [lassoFun]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (lassoForm_switchVec d A y ρ x i).2

/-- The constrained LASSO objective is $C^d$ abs-smooth for all `1 ≤ d`. -/
theorem isAbsSmooth_lassoFun {d p n : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (ρ : ℝ) :
    IsAbsSmooth d (lassoFun A y ρ) := by
  rw [← funext (lassoForm_eval d A y ρ)]
  exact (lassoForm d A y ρ).isAbsSmooth hd

/-- Closed-form incremental abs-linearization `Δf(x̄; Δx)` of the LASSO objective
(Section 4.3). -/
@[nolint defsWithUnderscore]
noncomputable def lassoAbsLinearize {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (xBar dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (euclidMulVec A xBar - y) (euclidMulVec A dx) +
    ρ * ((∑ i : Fin n, |xBar i + dx i|) - ∑ i : Fin n, |xBar i|)

/-- For every regularization parameter `0 ≤ ρ` and base point `xBar`, the LASSO abs-linearization
`dx ↦ lassoAbsLinearize A y ρ xBar dx` is globally convex on `ℝ^n` (Section 1, lines 329–331;
Section 3.1, lines 956–958; Section 4.3, lines 1677–1684). -/
theorem convexOn_lassoAbsLinearize {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (lassoAbsLinearize A y ρ xBar) := by
  let aLin : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦
      inner ℝ (euclidMulVec A xBar - y) (euclidMulVec A (EuclideanSpace.single j 1))
  let cLin : ℝ := -(ρ * ∑ i : Fin n, |xBar i|)
  have hlin_eq : ∀ dx : EuclideanSpace ℝ (Fin n),
      inner ℝ (euclidMulVec A xBar - y) (euclidMulVec A dx) - ρ * ∑ i : Fin n, |xBar i| =
        inner ℝ aLin dx + cLin := by
    intro dx
    have hdecomp := sum_eq_sum_single_euclid dx
    have hmap : inner ℝ (euclidMulVec A xBar - y) (euclidMulVec A dx) =
        ∑ j : Fin n,
          dx j *
            inner ℝ (euclidMulVec A xBar - y) (euclidMulVec A (EuclideanSpace.single j 1)) := by
      conv_lhs => rw [hdecomp]
      have hmul_sum :
          euclidMulVec A (∑ j : Fin n, dx j • EuclideanSpace.single j 1) =
            ∑ j : Fin n, dx j • euclidMulVec A (EuclideanSpace.single j 1) := by
        change A.toEuclideanLin (∑ j : Fin n, dx j • EuclideanSpace.single j 1) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact map_smul A.toEuclideanLin (dx j) (EuclideanSpace.single j 1)
      rw [hmul_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
    rw [hmap, PiLp.inner_apply]
    simp only [aLin, cLin, RCLike.inner_apply, conj_trivial]
    ring
  have hl1_conv : ConvexOn ℝ Set.univ
      (fun dx : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |xBar i + dx i|) := by
    suffices h : ∀ s : Finset (Fin n),
        ConvexOn ℝ Set.univ (fun dx : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, |xBar i + dx i|) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (convexOn_const (0 : ℝ) convex_univ :
          ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)))
    | insert i s hi ih =>
        have hsplit :
            (fun dx : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ insert i s, |xBar j + dx j|) =
            (fun dx : EuclideanSpace ℝ (Fin n) ↦ |xBar i + dx i|) +
              (fun dx : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, |xBar j + dx j|) := by
          ext dx
          exact Finset.sum_insert hi
        rw [hsplit]
        have hcoord_abs :
            (fun dx : EuclideanSpace ℝ (Fin n) ↦ |xBar i + dx i|) =
              fun dx ↦ |inner ℝ (EuclideanSpace.single i 1) dx + xBar i| := by
          ext dx
          simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, add_comm]
        rw [hcoord_abs]
        exact (convexOn_abs_affine (EuclideanSpace.single i 1) (xBar i)).add ih
  have heq : lassoAbsLinearize A y ρ xBar =
      (fun dx ↦ inner ℝ aLin dx + cLin) +
        ρ • (fun dx : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |xBar i + dx i|) := by
    ext dx
    simp only [lassoAbsLinearize, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hlin_eq dx]
  rw [heq]
  exact (convexOn_affine aLin cLin).add (hl1_conv.smul hρ)

/-- The incremental abs-linearization of `lassoForm d A y ρ` equals `lassoAbsLinearize A y ρ`
(Section 4.3). -/
theorem lassoForm_absLinearize (d : ℕ) {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (xBar dx : EuclideanSpace ℝ (Fin n)) :
    (lassoForm d A y ρ).absLinearize xBar dx = lassoAbsLinearize A y ρ xBar dx := by
  let s := n + n
  let zBar := (lassoForm d A y ρ).switchVec xBar
  let p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s) :=
    (xBar, zBar, euclidAbs zBar)
  let Df : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)) →L[ℝ]
      EuclideanSpace ℝ (Fin s) :=
    ∑ k : Fin s,
      (Sum.elim
        (fun i : Fin n ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _))
        (fun i : Fin n ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
        (finSumFinEquiv.symm k)).smulRight
      (WithLp.toLp 2 (fun j : Fin s ↦ if j = k then (1 : ℝ) else 0))
  have hDf_eval : ∀ (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
      EuclideanSpace ℝ (Fin s)) (j : Fin s),
      Df v j =
        Sum.elim (fun i : Fin n ↦ v.1 i)
          (fun i : Fin n ↦ v.2.2 (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv.symm j) := by
    intro v j
    simp only [Df, sum_apply, ContinuousLinearMap.smulRight_apply]
    have hterm : ∀ k : Fin s,
        ((((fun i : Fin n ↦
              (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) ⊕ᵥ
            fun i : Fin n ↦
              (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).comp
                ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
          (finSumFinEquiv.symm k)) v •
          WithLp.toLp 2 (fun l : Fin s ↦ if l = k then (1 : ℝ) else 0)) =
        WithLp.toLp 2 (fun l : Fin s ↦ if l = k then
          Sum.elim (fun i : Fin n ↦ v.1 i)
            (fun i : Fin n ↦ v.2.2 (finSumFinEquiv (Sum.inl i)))
            (finSumFinEquiv.symm k) else 0) := by
      intro k
      ext l
      simp only [PiLp.smul_apply, smul_eq_mul]
      rcases finSumFinEquiv.symm k with i | i <;>
        (simp only [Sum.elim_inl, Sum.elim_inr, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; split_ifs <;>
          simp [mul_one])
    have hsum :
        (∑ k : Fin s,
          ((((fun i : Fin n ↦
                (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) ⊕ᵥ
              fun i : Fin n ↦
                (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).comp
                  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
            (finSumFinEquiv.symm k)) v •
            WithLp.toLp 2 (fun l : Fin s ↦ if l = k then (1 : ℝ) else 0))) =
        ∑ k : Fin s,
          WithLp.toLp 2 (fun l : Fin s ↦ if l = k then
            Sum.elim (fun i : Fin n ↦ v.1 i)
              (fun i : Fin n ↦ v.2.2 (finSumFinEquiv (Sum.inl i)))
              (finSumFinEquiv.symm k) else 0) :=
      Finset.sum_congr rfl fun k _ ↦ hterm k
    exact (congrArg (fun u : EuclideanSpace ℝ (Fin s) ↦ u.ofLp j) hsum).trans
      (sum_ite_ofLp_apply _ j)
  have hF : HasFDerivAt (lassoForm d A y ρ).switchFun Df p₀ := by
    have hsw : (lassoForm d A y ρ).switchFun = Df := by
      ext q j
      exact (hDf_eval q j).symm
    rw [hsw]
    exact Df.hasFDerivAt
  let zLin := ((lassoForm d A y ρ).absLinearizeForm xBar).switchVec dx
  have hsub := (lassoForm d A y ρ).absLinearizeForm_switchVec_sub_eq_fderiv xBar dx
  rw [hF.fderiv, ← (lassoForm d A y ρ).switchVec_eq xBar] at hsub
  have hzLin : ∀ i : Fin n,
      zLin (finSumFinEquiv (Sum.inl i)) = xBar i + dx i ∧
        zLin (finSumFinEquiv (Sum.inr i)) = |xBar i + dx i| := by
    intro i
    have hl0 := congrFun (congrArg WithLp.ofLp hsub) (finSumFinEquiv (Sum.inl i))
    change ((lassoForm d A y ρ).absLinearizeForm xBar).switchVec dx (finSumFinEquiv (Sum.inl i)) =
      ((lassoForm d A y ρ).switchVec xBar) (finSumFinEquiv (Sum.inl i)) +
        Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) (finSumFinEquiv (Sum.inl i)) at hl0
    rw [(lassoForm_switchVec d A y ρ xBar i).1, hDf_eval] at hl0
    simp only [Equiv.symm_apply_apply, Sum.elim_inl] at hl0
    change zLin (finSumFinEquiv (Sum.inl i)) = xBar i + dx i at hl0
    have hr0 := congrFun (congrArg WithLp.ofLp hsub) (finSumFinEquiv (Sum.inr i))
    rw [PiLp.add_apply] at hr0
    change ((lassoForm d A y ρ).absLinearizeForm xBar).switchVec dx (finSumFinEquiv (Sum.inr i)) =
      ((lassoForm d A y ρ).switchVec xBar) (finSumFinEquiv (Sum.inr i)) +
        Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) (finSumFinEquiv (Sum.inr i)) at hr0
    rw [(lassoForm_switchVec d A y ρ xBar i).2, hDf_eval] at hr0
    simp only [Equiv.symm_apply_apply, Sum.elim_inr, PiLp.sub_apply, euclidAbs_apply] at hr0
    change zLin (finSumFinEquiv (Sum.inr i)) =
      |xBar i| + (|zLin (finSumFinEquiv (Sum.inl i))| -
        |((lassoForm d A y ρ).switchVec xBar) (finSumFinEquiv (Sum.inl i))|) at hr0
    rw [(lassoForm_switchVec d A y ρ xBar i).1, hl0] at hr0
    exact ⟨hl0, by linarith⟩
  let affCLM : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s)) →L[ℝ]
      EuclideanSpace ℝ (Fin p) :=
    A.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)
  let u₀ : EuclideanSpace ℝ (Fin p) := euclidMulVec A xBar - y
  let Dg : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s)) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (((innerSL ℝ).isBoundedBilinearMap.deriv (u₀, u₀)).comp
      (affCLM.prod affCLM)) +
    ρ • ∑ i : Fin n,
      (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inr i))).comp
        (ContinuousLinearMap.snd ℝ _ _)
  have hG : HasFDerivAt (lassoForm d A y ρ).outFun Dg (xBar, zBar) := by
    have hout : (lassoForm d A y ρ).outFun =
        fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          (1 / 2 : ℝ) • innerSL ℝ (euclidMulVec A q.1 - y) (euclidMulVec A q.1 - y) +
            ρ • ∑ i : Fin n, q.2 (finSumFinEquiv (Sum.inr i)) := by
      ext q
      dsimp only [lassoForm]
      rw [← real_inner_self_eq_norm_sq, smul_eq_mul, smul_eq_mul]
      rfl
    rw [hout]
    have haff : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ euclidMulVec A q.1 - y)
        affCLM (xBar, zBar) :=
      affCLM.hasFDerivAt.sub_const y
    have hquad : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          (1 / 2 : ℝ) • innerSL ℝ (euclidMulVec A q.1 - y) (euclidMulVec A q.1 - y))
        ((1 / 2 : ℝ) • (((innerSL ℝ).isBoundedBilinearMap.deriv (u₀, u₀)).comp
          (affCLM.prod affCLM))) (xBar, zBar) :=
      (((innerSL ℝ).isBoundedBilinearMap.hasFDerivAt (u₀, u₀)).comp (xBar, zBar)
        (haff.prodMk haff)).const_smul (1 / 2 : ℝ)
    have hsum : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          ρ • ∑ i : Fin n, q.2 (finSumFinEquiv (Sum.inr i)))
        (ρ • ∑ i : Fin n,
          (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inr i))).comp
            (ContinuousLinearMap.snd ℝ _ _)) (xBar, zBar) := by
      have h1 : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
            ∑ i : Fin n, q.2 (finSumFinEquiv (Sum.inr i)))
          (∑ i : Fin n,
            (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inr i))).comp
              (ContinuousLinearMap.snd ℝ _ _)) (xBar, zBar) :=
        HasFDerivAt.fun_sum fun i _ ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inr i))).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin s)))).hasFDerivAt :
            HasFDerivAt
              (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
                q.2 (finSumFinEquiv (Sum.inr i))) _ (xBar, zBar))
      simpa [smul_eq_mul] using h1.const_mul ρ
    exact hquad.add hsum
  rw [(lassoForm d A y ρ).absLinearize_eq_fderiv_outFun xBar dx, hG.fderiv]
  change Dg (dx, zLin - zBar) = lassoAbsLinearize A y ρ xBar dx
  have hinner_symm : inner ℝ (euclidMulVec A dx) u₀ = inner ℝ u₀ (euclidMulVec A dx) :=
    real_inner_comm _ _
  simp only [Dg, lassoAbsLinearize, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.prod_apply, affCLM, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', sum_apply, IsBoundedBilinearMap.deriv_apply,
    smul_eq_mul]
  change (1 / 2 : ℝ) * (inner ℝ u₀ (euclidMulVec A dx) + inner ℝ (euclidMulVec A dx) u₀) +
      ρ * ∑ i : Fin n, (zLin (finSumFinEquiv (Sum.inr i)) - zBar (finSumFinEquiv (Sum.inr i))) =
    inner ℝ u₀ (euclidMulVec A dx) +
      ρ * ((∑ i : Fin n, |xBar i + dx i|) - ∑ i : Fin n, |xBar i|)
  rw [hinner_symm, Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ i : Fin n, zLin (finSumFinEquiv (Sum.inr i))) -
        ∑ i : Fin n, zBar (finSumFinEquiv (Sum.inr i)) =
      (∑ i : Fin n, |xBar i + dx i|) - ∑ i : Fin n, |xBar i| := by
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · exact (hzLin i).2
    · exact (lassoForm_switchVec d A y ρ xBar i).2
  rw [hsum_eq]
  ring

/-- Global convexity of `(lassoForm d A y ρ).absLinearize xBar` on `ℝ^n` for `0 ≤ ρ`
(Section 4.3). -/
theorem convexOn_lassoForm_absLinearize (d : ℕ) {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ ((lassoForm d A y ρ).absLinearize xBar) := by
  rw [funext (lassoForm_absLinearize d A y ρ xBar)]
  exact convexOn_lassoAbsLinearize A y hρ xBar

end ConstrainedLASSO

/-! ### Intended-domain non-vacuity sanity checks -/

section NonVacuity

/-- Symmetric bound-constrained hypercube `{x ∈ ℝ^n | ∀ i, -B ≤ x_i ≤ B}` (Section 4.3,
line 1692). -/
@[nolint defsWithUnderscore]
def boxConstraint (n : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-B) B}

/-- For `0 ≤ B`, `boxConstraint n B` is nonempty (contains `0`). -/
theorem nonempty_boxConstraint {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (boxConstraint n B).Nonempty :=
  ⟨0, fun _ ↦ ⟨by simp [hB], by simp [hB]⟩⟩

/-- `boxConstraint n B` is convex for every `n` and `B`. -/
theorem convex_boxConstraint (n : ℕ) (B : ℝ) : Convex ℝ (boxConstraint n B) := by
  have heq : boxConstraint n B =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Icc (-B) B := by
    ext x
    simp [boxConstraint]
  rw [heq]
  exact convex_iInter fun i ↦
    (convex_Icc (-B) B).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

/-- `boxConstraint n B` is compact for every `n` and `B`. -/
theorem isCompact_boxConstraint (n : ℕ) (B : ℝ) : IsCompact (boxConstraint n B) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have heq : boxConstraint n B =
        ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Icc (-B) B := by
      ext x
      simp [boxConstraint]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
    refine ⟨Real.sqrt ((n : ℝ) * B ^ 2) + 1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) * B ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)), (x i) ^ 2 ≤ B ^ 2 := by
        intro i _
        obtain ⟨hlo, hhi⟩ := hx i
        rw [sq_le_sq]
        rw [abs_le] at *
        rcases le_total 0 B with hB | hB
        · rw [abs_of_nonneg hB]
          exact ⟨hlo, hhi⟩
        · have hB0 : B = 0 := by linarith
          subst hB0
          simp only [neg_zero, abs_zero] at *
          exact ⟨hlo, hhi⟩
      refine (Finset.sum_le_sum hcoord).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm : ‖x‖ ≤ Real.sqrt ((n : ℝ) * B ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    linarith

/-- On any nonempty compact convex set `C`, any $C^d$ abs-smooth form `R`, any feasible initial
point `x₀ ∈ C`, and any step-size sequence `α_t ∈ (0, 1]`, there exists an infinite ASFW iterate
sequence `(x_t, v_t)` starting at `x_0 = x₀`. -/
theorem exists_asfwSequence_of_compact_convex {d n s : ℕ} (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ C)
    {α : ℕ → ℝ} (hα : ∀ t : ℕ, 0 < α t ∧ α t ≤ 1) :
    ∃ x v : ℕ → EuclideanSpace ℝ (Fin n), x 0 = x₀ ∧ IsASFWSequence R C α x v := by
  have hex : ∀ (y : EuclideanSpace ℝ (Fin n)) (αt : ℝ),
      ∃ v ∈ C, IsASFWSubproblemSol R C y αt v := by
    intro y αt
    have hstep : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ αt • (w - y)) :=
      (continuous_const (y := αt)).smul (continuous_id.sub (continuous_const (y := y)))
    have hcont :
        ContinuousOn (fun w : EuclideanSpace ℝ (Fin n) ↦ R.absLinearize y (αt • (w - y))) C :=
      ((R.continuous_absLinearize y).comp hstep).continuousOn
    obtain ⟨v, hvC, hvmin⟩ := hC_comp.exists_isMinOn hC_ne hcont
    refine ⟨v, hvC, ?_⟩
    rw [isASFWSubproblemSol_def]
    exact ⟨hvC, fun w hwC ↦ hvmin hwC⟩
  choose sol hsolC hsol using hex
  let x : ℕ → EuclideanSpace ℝ (Fin n) :=
    Nat.rec x₀ (fun t xt ↦ (1 - α t) • xt + α t • sol xt (α t))
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ sol (x t) (α t)
  refine ⟨x, v, rfl, ?_⟩
  rw [isASFWSequence_def]
  exact ⟨hx₀, hα, fun t ↦ hsol (x t) (α t), fun _ ↦ rfl⟩

/-- Non-degenerate intended-domain witness for Section 4.3 bound-constrained LASSO (`d = 2`,
`n = 2`, `p = 2`) on the compact convex box `C = [-5, 5]²` with standard step size
`α_t = 1 / √(1 + t)`. -/
theorem exists_nondegenerate_lasso_asfwSequence :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 3)
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let C : Set (EuclideanSpace ℝ (Fin 2)) := boxConstraint 2 5
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -3]
    let α : ℕ → ℝ := fun t ↦ 1 / Real.sqrt (1 + (t : ℝ))
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      ∃ x v : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = x₀ ∧ IsASFWSequence (lassoForm 2 A y 1) C α x v := by
  intro A y C x₀ α
  have hx₀ : x₀ ∈ C := by
    intro i
    fin_cases i <;> simp [x₀] <;> norm_num
  have hα : ∀ t : ℕ, 0 < α t ∧ α t ≤ 1 := by
    intro t
    have h1 : (1 : ℝ) ≤ 1 + (t : ℝ) := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    have hsqrt : 1 ≤ Real.sqrt (1 + (t : ℝ)) := by
      simp
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ hsqrt (by positivity)
  obtain ⟨x, v, hx0_eq, hseq⟩ :=
    exists_asfwSequence_of_compact_convex (lassoForm 2 A y 1)
      (nonempty_boxConstraint (by norm_num)) (isCompact_boxConstraint 2 5) hx₀ hα
  exact ⟨nonempty_boxConstraint (by norm_num), isCompact_boxConstraint 2 5,
    convex_boxConstraint 2 5, x, v, hx0_eq, hseq⟩

end NonVacuity

end Papers.arxiv_2303_09881
