module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, F. Akrami, "Classifying weak
   phase retrieval", arXiv:2301.03520, https://arxiv.org/abs/2301.03520. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03520.WeakPhaseBasics

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Full-Spark Orthonormal Continuation and Perturbation Polynomials

Constructs full-spark orthonormal continuations of the canonical orthonormal basis in
`EuclideanSpace ℝ (Fin n)` via polynomial non-vanishing on Zariski-dense parameter spaces,
together with full-spark density perturbations of arbitrary `m`-element families for
`m ≥ 2 * n - 1` (`arXiv:2301.03520`, Section 5).

## Main declarations

- `Papers.arxiv_2301_03520.exists_orthonormal_tail_isFullSparkFamily`:
  for every `n ≥ 2`, there exists an orthonormal sequence
  `w : Fin (n - 2) → EuclideanSpace ℝ (Fin n)` such that appending `w` to the standard basis
  yields a `(2n - 2)`-vector full-spark family in `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2301_03520.exists_fullSparkFamily_within`:
  every `m`-element family in `EuclideanSpace ℝ (Fin n)` can be
  arbitrarily closely approximated in `ℓ¹`-sum distance by a full-spark family.

## Source correspondence

Corresponds to the full-spark orthonormal continuation cited from `[CCPW13]` in Section 5 of
`main.tex` (line 413) and the Zariski-density perturbation used
to establish the sharp boundary at `m = 2n - 1`.

## Formalization Notes

None (supporting construction for Section 5).
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_03520

section FullSparkPoly

private def polyDot {n : ℕ} {σ : Type*}
    (u v : Fin n → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ r : Fin n, u r * v r

private lemma eval_polyDot {n : ℕ} {σ : Type*} (x : σ → ℝ)
    (u v : Fin n → MvPolynomial σ ℝ) :
    MvPolynomial.eval x (polyDot u v) =
      ⟪WithLp.toLp 2 (fun r ↦ MvPolynomial.eval x (u r)),
        WithLp.toLp 2 (fun r ↦ MvPolynomial.eval x (v r))⟫_ℝ := by
  simp only [polyDot, map_sum, map_mul, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial, mul_comm]

private def gsPolyVec (n k : ℕ) (j : Fin k) (r : Fin n) :
    MvPolynomial (Fin k × Fin n) ℝ :=
  let prodNorm : MvPolynomial (Fin k × Fin n) ℝ :=
    ∏ i : Fin j.1,
      polyDot (gsPolyVec n k ⟨i.1, i.2.trans j.2⟩) (gsPolyVec n k ⟨i.1, i.2.trans j.2⟩)
  prodNorm * MvPolynomial.X (j, r) -
    ∑ i : Fin j.1,
      (polyDot (gsPolyVec n k ⟨i.1, i.2.trans j.2⟩) (fun s ↦ MvPolynomial.X (j, s)) *
        ∏ m_1 ∈ (Finset.univ : Finset (Fin j.1)).erase i,
          polyDot (gsPolyVec n k ⟨m_1.1, m_1.2.trans j.2⟩)
            (gsPolyVec n k ⟨m_1.1, m_1.2.trans j.2⟩)) *
        gsPolyVec n k ⟨i.1, i.2.trans j.2⟩ r
termination_by j.1

private def gsNormSqPoly (n k : ℕ) (j : Fin k) : MvPolynomial (Fin k × Fin n) ℝ :=
  polyDot (gsPolyVec n k j) (gsPolyVec n k j)

private lemma gsPolyVec_apply (n k : ℕ) (j : Fin k) (r : Fin n) :
    gsPolyVec n k j r =
      (∏ i : Fin j.1, gsNormSqPoly n k ⟨i.1, i.2.trans j.2⟩) * MvPolynomial.X (j, r) -
        ∑ i : Fin j.1,
          (polyDot (gsPolyVec n k ⟨i.1, i.2.trans j.2⟩) (fun s ↦ MvPolynomial.X (j, s)) *
            ∏ m_1 ∈ (Finset.univ : Finset (Fin j.1)).erase i,
              gsNormSqPoly n k ⟨m_1.1, m_1.2.trans j.2⟩) *
            gsPolyVec n k ⟨i.1, i.2.trans j.2⟩ r := by
  conv_lhs => unfold gsPolyVec
  rfl

private lemma eval_gsPolyVec_eq_smul_gramSchmidt {n k : ℕ} (x : Fin k × Fin n → ℝ) :
    ∀ (m : ℕ) (hm : m < k),
      (∀ i : Fin m, MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩) ≠ 0) →
      WithLp.toLp 2 (fun r ↦ MvPolynomial.eval x (gsPolyVec n k ⟨m, hm⟩ r)) =
        (∏ i : Fin m, MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩)) •
          InnerProductSpace.gramSchmidt ℝ
            (fun j : Fin k ↦ WithLp.toLp 2 fun r ↦ x (j, r)) ⟨m, hm⟩ := by
  let f : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun r ↦ x (j, r)
  let v : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦
    WithLp.toLp 2 fun r ↦ MvPolynomial.eval x (gsPolyVec n k j r)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm hq
      have hih_i (i : Fin m) :
          v ⟨i.1, i.2.trans hm⟩ =
            (∏ t : Fin i.1,
              MvPolynomial.eval x (gsNormSqPoly n k ⟨t.1, t.2.trans (i.2.trans hm)⟩)) •
              InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩ :=
        ih i.1 i.2 (i.2.trans hm) fun t ↦ hq ⟨t.1, t.2.trans i.2⟩
      have hv_norm_sq (i : Fin m) :
          ‖v ⟨i.1, i.2.trans hm⟩‖ ^ 2 =
            MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩) := by
        rw [← real_inner_self_eq_norm_sq]
        exact (eval_polyDot x _ _).symm
      have hg_ne (i : Fin m) : InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩ ≠ 0 := by
        intro hg0
        have hv0 : v ⟨i.1, i.2.trans hm⟩ = 0 := by rw [hih_i i, hg0, smul_zero]
        have hq0 : MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩) = 0 := by
          rw [← hv_norm_sq i, hv0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact hq i hq0
      have hterm (i : Fin m) :
          (⟪InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ /
              ‖InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩‖ ^ 2) •
            InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩ =
            (⟪v ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ /
              MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩)) •
              v ⟨i.1, i.2.trans hm⟩ := by
        let α : ℝ :=
          ∏ t : Fin i.1, MvPolynomial.eval x (gsNormSqPoly n k ⟨t.1, t.2.trans (i.2.trans hm)⟩)
        have hα : α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ hq ⟨t.1, t.2.trans i.2⟩
        have hvi :
            v ⟨i.1, i.2.trans hm⟩ = α • InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩ :=
          hih_i i
        have hnorm : MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩) =
            α ^ 2 * ‖InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩‖ ^ 2 := by
          rw [← hv_norm_sq i, hvi, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have hinner : ⟪v ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ =
            α * ⟪InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ := by
          rw [hvi, inner_smul_left, starRingEnd_apply, star_trivial]
        have hg_norm_ne :
            ‖InnerProductSpace.gramSchmidt ℝ f ⟨i.1, i.2.trans hm⟩‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg_ne i))
        rw [hinner, hnorm, hvi, smul_smul]
        congr 1
        field_simp
      have hgs_eq : InnerProductSpace.gramSchmidt ℝ f ⟨m, hm⟩ =
          f ⟨m, hm⟩ - ∑ i : Fin m,
            (⟪v ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ /
              MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩)) •
              v ⟨i.1, i.2.trans hm⟩ := by
        have hdef := InnerProductSpace.gramSchmidt_def'' ℝ f ⟨m, hm⟩
        have hsum_sub : f ⟨m, hm⟩ - ∑ i ∈ Finset.Iio (⟨m, hm⟩ : Fin k),
            (⟪InnerProductSpace.gramSchmidt ℝ f i, f ⟨m, hm⟩⟫_ℝ /
              (‖InnerProductSpace.gramSchmidt ℝ f i‖ : ℝ) ^ 2) •
              InnerProductSpace.gramSchmidt ℝ f i =
            InnerProductSpace.gramSchmidt ℝ f ⟨m, hm⟩ :=
          sub_eq_of_eq_add hdef
        rw [← hsum_sub]
        congr 1
        let F : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦
          (⟪InnerProductSpace.gramSchmidt ℝ f i, f ⟨m, hm⟩⟫_ℝ /
            (‖InnerProductSpace.gramSchmidt ℝ f i‖ : ℝ) ^ 2) •
            InnerProductSpace.gramSchmidt ℝ f i
        have h1 : ∑ i ∈ Finset.Iio (⟨m, hm⟩ : Fin k), F i =
            ∑ i : Fin m, F ⟨i.1, i.2.trans hm⟩ := by
          let emb : Fin m ↪ Fin k :=
            ⟨fun i ↦ ⟨i.1, i.2.trans hm⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
          have himg : Finset.univ.map emb = Finset.Iio (⟨m, hm⟩ : Fin k) := by
            ext i
            simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def, emb]
            exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
          rw [← himg, Finset.sum_map]
          rfl
        change ∑ i ∈ Finset.Iio (⟨m, hm⟩ : Fin k), F i = _
        rw [h1]
        exact Finset.sum_congr rfl fun i _ ↦ hterm i
      let P : ℝ := ∏ i : Fin m, MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩)
      have h_mul_gs : P • InnerProductSpace.gramSchmidt ℝ f ⟨m, hm⟩ =
          P • f ⟨m, hm⟩ - ∑ i : Fin m,
            P • ((⟪v ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ /
              MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩)) •
              v ⟨i.1, i.2.trans hm⟩) := by
        rw [hgs_eq, smul_sub, Finset.smul_sum]
      rw [h_mul_gs]
      refine PiLp.ext fun r ↦ ?_
      change MvPolynomial.eval x (gsPolyVec n k ⟨m, hm⟩ r) = _
      rw [gsPolyVec_apply, map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_sum,
        WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, map_prod, eval_polyDot]
      have hdot_eq :
          ⟪WithLp.toLp 2 (fun s ↦ MvPolynomial.eval x (gsPolyVec n k ⟨i.1, i.2.trans hm⟩ s)),
            WithLp.toLp 2 (fun s ↦ MvPolynomial.eval x (MvPolynomial.X (⟨m, hm⟩, s)))⟫_ℝ =
            ⟪v ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ := by
        simp [v, f]
      rw [hdot_eq]
      have hP_split :
          P = MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩) *
            ∏ m_1 ∈ (Finset.univ : Finset (Fin m)).erase i,
              MvPolynomial.eval x (gsNormSqPoly n k ⟨m_1.1, m_1.2.trans hm⟩) := by
        simpa [P] using (Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
          (fun m_1 ↦ MvPolynomial.eval x (gsNormSqPoly n k ⟨m_1.1, m_1.2.trans hm⟩))
          (Finset.mem_univ i)).symm
      rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
      have hqi_ne : MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩) ≠ 0 := hq i
      change (⟪v ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ *
          ∏ m_1 ∈ (Finset.univ : Finset (Fin m)).erase i,
            MvPolynomial.eval x (gsNormSqPoly n k ⟨m_1.1, m_1.2.trans hm⟩)) *
          MvPolynomial.eval x (gsPolyVec n k ⟨i.1, i.2.trans hm⟩ r) =
        P * ((⟪v ⟨i.1, i.2.trans hm⟩, f ⟨m, hm⟩⟫_ℝ /
            MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩)) *
            MvPolynomial.eval x (gsPolyVec n k ⟨i.1, i.2.trans hm⟩ r))
      rw [hP_split]
      field_simp

private lemma eval_gsPolyVec_of_orthonormal {n k : ℕ} (x : Fin k × Fin n → ℝ)
    (hx : Orthonormal ℝ (fun j : Fin k ↦ WithLp.toLp 2 fun r ↦ x (j, r))) :
    ∀ (m : ℕ) (hm : m < k),
      MvPolynomial.eval x (gsNormSqPoly n k ⟨m, hm⟩) = 1 ∧
      WithLp.toLp 2 (fun r ↦ MvPolynomial.eval x (gsPolyVec n k ⟨m, hm⟩ r)) =
        WithLp.toLp 2 fun r ↦ x (⟨m, hm⟩, r) := by
  let f : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun r ↦ x (j, r)
  have hgs : ∀ (m : ℕ) (hm : m < k),
      InnerProductSpace.gramSchmidt ℝ f ⟨m, hm⟩ = f ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
        intro hm
        have hsum0 : ∑ i ∈ Finset.Iio (⟨m, hm⟩ : Fin k),
            (ℝ ∙ InnerProductSpace.gramSchmidt ℝ f i).starProjection (f ⟨m, hm⟩) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hij : i < ⟨m, hm⟩ := Finset.mem_Iio.mp hi
          have hih := ihm i.1 hij i.2
          change InnerProductSpace.gramSchmidt ℝ f i = f i at hih
          rw [hih, Submodule.starProjection_singleton, hx.2 hij.ne]
          simp
        have hgs_def := InnerProductSpace.gramSchmidt_def ℝ f ⟨m, hm⟩
        rw [hsum0, sub_zero] at hgs_def
        exact hgs_def
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      have hq_prev : ∀ i : Fin m,
          MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩) ≠ 0 := fun i ↦ by
        rw [(ih i.1 i.2 (i.2.trans hm)).1]
        exact one_ne_zero
      have hvec : WithLp.toLp 2 (fun r ↦ MvPolynomial.eval x (gsPolyVec n k ⟨m, hm⟩ r)) =
          f ⟨m, hm⟩ := by
        rw [eval_gsPolyVec_eq_smul_gramSchmidt x m hm hq_prev, hgs m hm]
        have hprod1 :
            (∏ i : Fin m, MvPolynomial.eval x (gsNormSqPoly n k ⟨i.1, i.2.trans hm⟩)) = 1 :=
          Finset.prod_eq_one fun i _ ↦ (ih i.1 i.2 (i.2.trans hm)).1
        rw [hprod1, one_smul]
      refine ⟨?_, hvec⟩
      calc MvPolynomial.eval x (gsNormSqPoly n k ⟨m, hm⟩)
          = ‖WithLp.toLp 2 (fun r ↦ MvPolynomial.eval x (gsPolyVec n k ⟨m, hm⟩ r))‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq]
              exact eval_polyDot x _ _
        _ = ‖f ⟨m, hm⟩‖ ^ 2 := by rw [hvec]
        _ = 1 := by rw [hx.1 ⟨m, hm⟩, one_pow]

private noncomputable def minorPoly {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (2 * n - 2))) (hI : I.card = n) :
    MvPolynomial (Fin (n - 2) × Fin n) ℝ :=
  let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n - 2) × Fin n) ℝ) := Matrix.of fun r c ↦
    Fin.append
      (fun i : Fin n ↦ if r = i then 1 else 0)
      (fun j : Fin (n - 2) ↦ gsPolyVec n (n - 2) j r)
      (Fin.cast (by omega) (eI c).1)
  M.det

private lemma eval_minorPoly_eq_det {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (2 * n - 2))) (hI : I.card = n)
    (x : Fin (n - 2) × Fin n → ℝ) :
    let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    MvPolynomial.eval x (minorPoly hn I hI) =
      (Matrix.of fun r (col : Fin n) ↦
        Fin.append
          (fun i : Fin n ↦ (e i) r)
          (fun j : Fin (n - 2) ↦ MvPolynomial.eval x (gsPolyVec n (n - 2) j r))
          (Fin.cast (by omega) (eI col).1)).det := by
  intro eI e
  dsimp only [minorPoly]
  rw [RingHom.map_det]
  congr 1
  ext r col
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
  set idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI col).1
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · rw [Fin.append_left, Fin.append_left]
    simp only [e, PiLp.single_apply]
    by_cases hri : r = i
    · subst hri; simp
    · rw [ite_eq_right hri, map_zero]
      exact (ite_eq_right hri).symm
  · rw [Fin.append_right, Fin.append_right]

private lemma minorPoly_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (2 * n - 2))) (hI : I.card = n) :
    minorPoly hn I hI ≠ 0 := by
  classical
  intro h0
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let σ := Fin (n - 2) × Fin n
  let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    (Fin.cast (by omega : n + (n - 2) = 2 * n - 2) (Fin.castAdd (n - 2) i)) ∈ I
  let T : Finset (Fin (n - 2)) := Finset.univ.filter fun j : Fin (n - 2) ↦
    (Fin.cast (by omega : n + (n - 2) = 2 * n - 2) (Fin.natAdd n j)) ∈ I
  have hST_card : S.card + T.card = n := by
    let fSum : Fin n ⊕ Fin (n - 2) ≃ Fin (2 * n - 2) :=
      finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
    have hmap : I = (S.map ⟨fSum ∘ Sum.inl, fSum.injective.comp Sum.inl_injective⟩) ∪
        (T.map ⟨fSum ∘ Sum.inr, fSum.injective.comp Sum.inr_injective⟩) := by
      ext a
      obtain ⟨s, rfl⟩ := fSum.surjective a
      rcases s with i | j
      · simp only [S, fSum, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Function.comp_apply, Equiv.trans_apply, finSumFinEquiv_apply_left,
          RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro ha; left; exact ⟨i, ha, rfl⟩
        · rintro (⟨i', hi', hfi⟩ | ⟨j', _, hfj⟩)
          · exact (Sum.inl.inj (fSum.injective hfi)) ▸ hi'
          · exact False.elim (Sum.inl_ne_inr (fSum.injective hfj).symm)
      · simp only [T, fSum, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Function.comp_apply, Equiv.trans_apply, finSumFinEquiv_apply_right,
          RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro ha; right; exact ⟨j, ha, rfl⟩
        · rintro (⟨i', _, hfi⟩ | ⟨j', hj', hfj⟩)
          · exact False.elim (Sum.inl_ne_inr (fSum.injective hfi))
          · exact (Sum.inr.inj (fSum.injective hfj)) ▸ hj'
    have hdisj : Disjoint
        (S.map ⟨fSum ∘ Sum.inl, fSum.injective.comp Sum.inl_injective⟩)
        (T.map ⟨fSum ∘ Sum.inr, fSum.injective.comp Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h2
      exact Sum.inl_ne_inr (fSum.injective (hi.trans hj.symm))
    have hcard := hI
    rw [hmap, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard
    exact hcard
  let Sc : Finset (Fin n) := Finset.univ \ S
  have hSc_card : Sc.card = T.card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) S
    simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at h
    change Sc.card + S.card = n at h
    omega
  let Tc : Finset (Fin (n - 2)) := Finset.univ \ T
  have hTc_le_S : Tc.card ≤ S.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (n - 2))) T
    simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at h1
    change Tc.card + T.card = n - 2 at h1
    omega
  let embT : T ≃ Sc :=
    ((Finset.orderIsoOfFin T rfl).symm.trans (Finset.orderIsoOfFin Sc hSc_card)).toEquiv
  obtain ⟨embTc⟩ := Function.Embedding.nonempty_of_card_le (α := Tc) (β := S)
    (by simpa [Fintype.card_coe] using hTc_le_S)
  let φ : Fin (n - 2) → Fin n := fun j ↦
    if hj : j ∈ T then (embT ⟨j, hj⟩).1
    else (embTc ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ by
    by_cases hj₁ : j₁ ∈ T <;> by_cases hj₂ : j₂ ∈ T
    · have h1 : φ j₁ = (embT ⟨j₁, hj₁⟩).1 := dite_eq_left hj₁
      have h2 : φ j₂ = (embT ⟨j₂, hj₂⟩).1 := dite_eq_left hj₂
      exact congrArg Subtype.val (embT.injective (Subtype.ext (h1.symm.trans (h.trans h2))))
    · exfalso
      have h1 : φ j₁ = (embT ⟨j₁, hj₁⟩).1 := dite_eq_left hj₁
      have h2 : φ j₂ = (embTc ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩).1 :=
        dite_eq_right hj₂
      have hmem1 := (embT ⟨j₁, hj₁⟩).2
      have hmem2 := (embTc ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩).2
      rw [h1.symm.trans (h.trans h2), Finset.mem_sdiff] at hmem1
      exact hmem1.2 hmem2
    · exfalso
      have h1 : φ j₁ = (embTc ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩).1 :=
        dite_eq_right hj₁
      have h2 : φ j₂ = (embT ⟨j₂, hj₂⟩).1 := dite_eq_left hj₂
      have hmem1 := (embTc ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩).2
      have hmem2 := (embT ⟨j₂, hj₂⟩).2
      rw [← h1.symm.trans (h.trans h2), Finset.mem_sdiff] at hmem2
      exact hmem2.2 hmem1
    · have h1 : φ j₁ = (embTc ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩).1 :=
        dite_eq_right hj₁
      have h2 : φ j₂ = (embTc ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩).1 :=
        dite_eq_right hj₂
      exact congrArg Subtype.val (embTc.injective (Subtype.ext (h1.symm.trans (h.trans h2))))
  let xI : σ → ℝ := fun p ↦ (e (φ p.1)) p.2
  have hxI_orth : Orthonormal ℝ (fun t : Fin (n - 2) ↦ WithLp.toLp 2 fun r ↦ xI (t, r)) := by
    rw [orthonormal_iff_ite]
    intro t₁ t₂
    have heq1 : (WithLp.toLp 2 fun r ↦ xI (t₁, r)) = e (φ t₁) := PiLp.ext fun _ ↦ rfl
    have heq2 : (WithLp.toLp 2 fun r ↦ xI (t₂, r)) = e (φ t₂) := PiLp.ext fun _ ↦ rfl
    rw [heq1, heq2, EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
    by_cases h : t₁ = t₂
    · subst h; simp
    · have hne : φ t₁ ≠ φ t₂ := hφ_inj.ne h
      rw [ite_eq_right h, ite_eq_right hne]
  let M_eval : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r (c : Fin n) ↦
    let idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI c).1
    Fin.append (fun i : Fin n ↦ (e i) r) (fun j : Fin (n - 2) ↦ (e (φ j)) r) idx
  have heval_mat : MvPolynomial.eval xI (minorPoly hn I hI) = M_eval.det := by
    rw [eval_minorPoly_eq_det]
    congr 1
    ext r c
    change Fin.append (fun i : Fin n ↦ (e i) r)
        (fun j : Fin (n - 2) ↦ MvPolynomial.eval xI (gsPolyVec n (n - 2) j r))
        (Fin.cast (by omega) (eI c).1) =
      Fin.append (fun i : Fin n ↦ (e i) r) (fun j : Fin (n - 2) ↦ (e (φ j)) r)
        (Fin.cast (by omega) (eI c).1)
    set idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI c).1
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
      have hvec := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r)
        (eval_gsPolyVec_of_orthonormal xI hxI_orth j.1 j.2).2
      simpa [xI] using hvec
  let ψ : Fin n → Fin n := fun c ↦
    let idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI c).1
    Fin.append id φ idx
  have hψ_inj : Function.Injective ψ := fun c₁ c₂ heq ↦ by
    let idx₁ : Fin (n + (n - 2)) := Fin.cast (by omega) (eI c₁).1
    let idx₂ : Fin (n + (n - 2)) := Fin.cast (by omega) (eI c₂).1
    have hmem_S {a : Fin (n + (n - 2))} (ha : Fin.cast (by omega) a ∈ I) :
        (∀ i, a = Fin.castAdd (n - 2) i → id i ∈ S) ∧
        (∀ j, a = Fin.natAdd n j → φ j ∈ Sc) := by
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hi] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩
      · rw [hj] at ha
        have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha⟩
        have hφj : φ j = (embT ⟨j, hjT⟩).1 := dite_eq_left hjT
        rw [hφj]
        exact (embT ⟨j, hjT⟩).2
    have ha₁ : Fin.cast (by omega : n + (n - 2) = 2 * n - 2) idx₁ ∈ I := by
      have : Fin.cast (by omega : n + (n - 2) = 2 * n - 2) idx₁ = (eI c₁).1 := by ext; rfl
      rw [this]; exact (eI c₁).2
    have ha₂ : Fin.cast (by omega : n + (n - 2) = 2 * n - 2) idx₂ ∈ I := by
      have : Fin.cast (by omega : n + (n - 2) = 2 * n - 2) idx₂ = (eI c₂).1 := by ext; rfl
      rw [this]; exact (eI c₂).2
    have hsplit (a : Fin (n + (n - 2))) :
        (∃ i : Fin n, a = Fin.castAdd (n - 2) i) ∨
        (∃ j : Fin (n - 2), a = Fin.natAdd n j) := by
      by_cases ha : a.1 < n
      · left; exact ⟨⟨a.1, ha⟩, by ext; rfl⟩
      · right; exact ⟨⟨a.1 - n, by omega⟩, by ext; simp [Fin.natAdd]; omega⟩
    have hidx_eq : idx₁ = idx₂ := by
      rcases hsplit idx₁ with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩ <;>
        rcases hsplit idx₂ with ⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩
      · have hψ1 : ψ c₁ = i₁ := by simp [ψ, idx₁, hi₁]
        have hψ2 : ψ c₂ = i₂ := by simp [ψ, idx₂, hi₂]
        rw [hψ1, hψ2] at heq
        rw [hi₁, hi₂, heq]
      · exfalso
        have hψ1 : ψ c₁ = i₁ := by simp [ψ, idx₁, hi₁]
        have hψ2 : ψ c₂ = φ j₂ := by simp [ψ, idx₂, hj₂]
        rw [hψ1, hψ2] at heq
        have h1 := (hmem_S ha₁).1 i₁ hi₁
        have h2 := (hmem_S ha₂).2 j₂ hj₂
        rw [← heq, Finset.mem_sdiff] at h2
        exact h2.2 h1
      · exfalso
        have hψ1 : ψ c₁ = φ j₁ := by simp [ψ, idx₁, hj₁]
        have hψ2 : ψ c₂ = i₂ := by simp [ψ, idx₂, hi₂]
        rw [hψ1, hψ2] at heq
        have h1 := (hmem_S ha₁).2 j₁ hj₁
        have h2 := (hmem_S ha₂).1 i₂ hi₂
        rw [heq, Finset.mem_sdiff] at h1
        exact h1.2 h2
      · have hψ1 : ψ c₁ = φ j₁ := by simp [ψ, idx₁, hj₁]
        have hψ2 : ψ c₂ = φ j₂ := by simp [ψ, idx₂, hj₂]
        rw [hψ1, hψ2] at heq
        rw [hj₁] at ha₁; rw [hj₂] at ha₂
        have hj₁T : j₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, ha₁⟩
        have hj₂T : j₂ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, ha₂⟩
        have hφ1 : φ j₁ = (embT ⟨j₁, hj₁T⟩).1 := dite_eq_left hj₁T
        have hφ2 : φ j₂ = (embT ⟨j₂, hj₂T⟩).1 := dite_eq_left hj₂T
        rw [hφ1, hφ2] at heq
        have hj_eq := congrArg Subtype.val (embT.injective (Subtype.ext heq))
        change j₁ = j₂ at hj_eq
        rw [hj₁, hj₂, hj_eq]
    have heI_eq : eI c₁ = eI c₂ := Subtype.ext (by
      have h := congrArg (Fin.cast (by omega : n + (n - 2) = 2 * n - 2)) hidx_eq
      exact Fin.ext (congrArg Fin.val h))
    exact eI.injective heI_eq
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, rfl⟩
  let eψ : Fin n ≃ Fin n := Equiv.ofBijective ψ hψ_bij
  have hM_eq_perm :
      M_eval = Matrix.transpose ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix eψ id) := by
    ext r c
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    dsimp only [M_eval, Matrix.of_apply, eψ, Equiv.ofBijective_apply]
    change Fin.append (fun i ↦ (e i) r) (fun j ↦ (e (φ j)) r) (Fin.cast (by omega) (eI c).1) =
      if Fin.append id φ (Fin.cast (by omega) (eI c).1) = r then 1 else 0
    set idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI c).1
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [Fin.append_left, Fin.append_left, id_eq]
      dsimp only [e]
      rw [PiLp.single_apply]
      by_cases hri : i = r
      · subst hri; simp only [ite_true]
      · have hir : r ≠ i := fun h ↦ hri h.symm
        rw [ite_eq_right hri, ite_eq_right hir]
    · rw [Fin.append_right, Fin.append_right]
      dsimp only [e]
      rw [PiLp.single_apply]
      by_cases hri : φ j = r
      · subst hri; simp only [ite_true]
      · have hir : r ≠ φ j := fun h ↦ hri h.symm
        rw [ite_eq_right hri, ite_eq_right hir]
  have hM_det_ne : M_eval.det ≠ 0 := by
    rw [hM_eq_perm, Matrix.det_transpose]
    have hperm := Matrix.det_permute eψ (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.det_one, mul_one] at hperm
    rw [hperm]
    exact Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign eψ))
  rw [h0, map_zero] at heval_mat
  exact hM_det_ne heval_mat.symm

private lemma prodNorm_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (∏ j : Fin (n - 2), gsNormSqPoly n (n - 2) j) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have horth : Orthonormal ℝ (fun t : Fin (n - 2) ↦ e ⟨t.1, by omega⟩) := by
    rw [orthonormal_iff_ite]
    intro t₁ t₂
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
    by_cases h : t₁ = t₂
    · subst h; simp
    · have hne : (⟨t₁.1, by omega⟩ : Fin n) ≠ ⟨t₂.1, by omega⟩ := fun heq ↦
        h (Fin.ext (Fin.mk.inj heq))
      rw [ite_eq_right h, ite_eq_right hne]
  let x0 : Fin (n - 2) × Fin n → ℝ := fun p ↦ (e ⟨p.1.1, by omega⟩) p.2
  have hx0_orth : Orthonormal ℝ (fun t : Fin (n - 2) ↦ WithLp.toLp 2 fun r ↦ x0 (t, r)) := by
    convert horth using 1
  have hev := (eval_gsPolyVec_of_orthonormal x0 hx0_orth j.1 j.2).1
  rw [h0, map_zero] at hev
  exact zero_ne_one hev

private noncomputable def prodNormPoly (n : ℕ) : MvPolynomial (Fin (n - 2) × Fin n) ℝ :=
  ∏ j : Fin (n - 2), gsNormSqPoly n (n - 2) j

private noncomputable def prodMinorsPoly {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial (Fin (n - 2) × Fin n) ℝ :=
  ∏ I ∈ (Finset.univ.powersetCard n (α := Fin (2 * n - 2))).attach,
    minorPoly hn I.1 (Finset.mem_powersetCard.mp I.2).2

private lemma prodMinorsPoly_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    prodMinorsPoly hn ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun I _ ↦
    minorPoly_ne_zero hn I.1 (Finset.mem_powersetCard.mp I.2).2

private lemma exists_eval_allMinorsPoly_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin (n - 2) × Fin n → ℝ,
      (∀ j : Fin (n - 2), MvPolynomial.eval x (gsNormSqPoly n (n - 2) j) ≠ 0) ∧
      (∀ I : Finset (Fin (2 * n - 2)), (hI : I.card = n) →
        MvPolynomial.eval x (minorPoly hn I hI) ≠ 0) := by
  classical
  let σ := Fin (n - 2) × Fin n
  let subSets := Finset.univ.powersetCard n (α := Fin (2 * n - 2))
  have hP_ne_zero : prodNormPoly n * prodMinorsPoly hn ≠ 0 :=
    mul_ne_zero (prodNorm_ne_zero hn) (prodMinorsPoly_ne_zero hn)
  obtain ⟨x, hx_ne⟩ : ∃ x : σ → ℝ,
      MvPolynomial.eval x (prodNormPoly n * prodMinorsPoly hn) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP_ne_zero (MvPolynomial.funext fun y ↦ by rw [hall y, map_zero])
  rw [map_mul, mul_ne_zero_iff] at hx_ne
  refine ⟨x, fun j ↦ ?_, fun I hI ↦ ?_⟩
  · have h1' := hx_ne.1
    rw [prodNormPoly, map_prod] at h1'
    exact Finset.prod_ne_zero_iff.mp h1' j (Finset.mem_univ j)
  · have h2' := hx_ne.2
    rw [prodMinorsPoly, map_prod] at h2'
    exact Finset.prod_ne_zero_iff.mp h2' ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩
      (Finset.mem_attach _ _)

/-- **Full-Spark Orthonormal Continuation**: for any `n ≥ 2`, letting `e i` be the standard
basis of `EuclideanSpace ℝ (Fin n)`, there exists an orthonormal sequence
`w : Fin (n - 2) → EuclideanSpace ℝ (Fin n)` such that the concatenated `(2n - 2)`-vector
family `Fin.append e w` (reindexed to `Fin (2 * n - 2)`) is full spark in
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_orthonormal_tail_isFullSparkFamily {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : Fin (n - 2) → EuclideanSpace ℝ (Fin n),
      Orthonormal ℝ w ∧
      IsFullSparkFamily (fun i : Fin (2 * n - 2) ↦
        Fin.append (fun k : Fin n ↦ EuclideanSpace.single k (1 : ℝ)) w
          (Fin.cast (by omega) i)) := by
  classical
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  obtain ⟨x, hq_ne, hmin_ne⟩ := exists_eval_allMinorsPoly_ne_zero hn
  let c : Fin (n - 2) → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun r ↦ x (j, r)
  let g : Fin (n - 2) → EuclideanSpace ℝ (Fin n) := InnerProductSpace.gramSchmidt ℝ c
  let w : Fin (n - 2) → EuclideanSpace ℝ (Fin n) := InnerProductSpace.gramSchmidtNormed ℝ c
  have hg_eq (j : Fin (n - 2)) :
      WithLp.toLp 2 (fun r ↦ MvPolynomial.eval x (gsPolyVec n (n - 2) j r)) =
        (∏ i : Fin j.1, MvPolynomial.eval x (gsNormSqPoly n (n - 2) ⟨i.1, i.2.trans j.2⟩)) •
          g j :=
    eval_gsPolyVec_eq_smul_gramSchmidt x j.1 j.2 fun i ↦ hq_ne ⟨i.1, i.2.trans j.2⟩
  have hg_ne (j : Fin (n - 2)) : g j ≠ 0 := fun hg0 ↦ by
    have hv0 := hg_eq j
    rw [hg0, smul_zero] at hv0
    have hq0 : MvPolynomial.eval x (gsNormSqPoly n (n - 2) j) = 0 := by
      have hdot := eval_polyDot x (gsPolyVec n (n - 2) j) (gsPolyVec n (n - 2) j)
      change MvPolynomial.eval x (gsNormSqPoly n (n - 2) j) = _ at hdot
      rw [hdot, hv0, inner_zero_left]
    exact hq_ne j hq0
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have hgn : ‖g i‖ ≠ 0 := norm_ne_zero_iff.mpr (hg_ne i)
      have hwn : w i ≠ 0 := by
        change (‖g i‖⁻¹ • g i) ≠ 0
        exact smul_ne_zero (inv_ne_zero hgn) (hg_ne i)
      have hnorm1 : ‖w i‖ = 1 := InnerProductSpace.gramSchmidtNormed_unit_length' hwn
      rw [real_inner_self_eq_norm_sq, hnorm1, one_pow, ite_eq_left rfl]
    · simp only [w, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, InnerProductSpace.gramSchmidt_orthogonal ℝ c hij,
        mul_zero, ite_eq_right hij]
  refine ⟨w, hw_orth, ?_⟩
  intro I hI
  have hdet_ne : MvPolynomial.eval x (minorPoly hn I hI) ≠ 0 := hmin_ne I hI
  let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
  let M_eval : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r (col : Fin n) ↦
    let idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI col).1
    Fin.append
      (fun i : Fin n ↦ (e i) r)
      (fun j : Fin (n - 2) ↦ MvPolynomial.eval x (gsPolyVec n (n - 2) j r))
      idx
  have hM_det : MvPolynomial.eval x (minorPoly hn I hI) = M_eval.det :=
    eval_minorPoly_eq_det hn I hI x
  rw [hM_det] at hdet_ne
  have hM_cols_li : LinearIndependent ℝ M_eval.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne
  let scale (col : Fin n) : ℝ :=
    let idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI col).1
    Fin.append
      (fun _ : Fin n ↦ 1)
      (fun j : Fin (n - 2) ↦
        (∏ i : Fin j.1, MvPolynomial.eval x (gsNormSqPoly n (n - 2) ⟨i.1, i.2.trans j.2⟩)) *
          ‖g j‖)
      idx
  have hscale_ne (col : Fin n) : scale col ≠ 0 := by
    dsimp only [scale]
    set idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI col).1
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [Fin.append_left]; exact one_ne_zero
    · rw [Fin.append_right]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne ⟨i.1, i.2.trans j.2⟩)
        (norm_ne_zero_iff.mpr (hg_ne j))
  have hsub_li : LinearIndependent ℝ (fun col : Fin n ↦
      Fin.append e w (Fin.cast (by omega) (eI col).1)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha col
    have ha' : ∑ col' : Fin n, (a col' / scale col') • M_eval.col col' = 0 := by
      ext r
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) ha
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hcoord]
      refine Finset.sum_congr rfl fun col' _ ↦ ?_
      dsimp only [scale, M_eval, Matrix.col_apply, Matrix.of_apply]
      set idx : Fin (n + (n - 2)) := Fin.cast (by omega) (eI col').1
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [Fin.append_left, Fin.append_left, Fin.append_left, div_one]
      · rw [Fin.append_right, Fin.append_right, Fin.append_right]
        have hgv := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) (hg_eq j)
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hgv
        have hwj : w j r = ‖g j‖⁻¹ * (g j r) := rfl
        rw [hgv, hwj]
        have hprod_ne : (∏ i : Fin j.1,
          MvPolynomial.eval x (gsNormSqPoly n (n - 2) ⟨i.1, i.2.trans j.2⟩)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne ⟨i.1, i.2.trans j.2⟩
        have hgn_ne : ‖g j‖ ≠ 0 := norm_ne_zero_iff.mpr (hg_ne j)
        field_simp
    have hdiv0 := Fintype.linearIndependent_iff.mp hM_cols_li _ ha' col
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (hscale_ne col)
  have hcomp := hsub_li.comp eI.symm eI.symm.injective
  have heq_fun : (fun x_1 : I ↦
      Fin.append (fun k ↦ EuclideanSpace.single k (1 : ℝ)) w (Fin.cast (by omega) x_1.1)) =
      (fun col ↦ Fin.append e w (Fin.cast (by omega) (eI col).1)) ∘ eI.symm := by
    ext x_1 r
    simp only [Function.comp_apply, e]
    have h1 : (eI (eI.symm x_1)).1 = x_1.1 := congrArg Subtype.val (eI.apply_symm_apply x_1)
    change (Fin.append (fun k ↦ EuclideanSpace.single k 1) w
        (Fin.cast (by omega) x_1.1)) r =
      (Fin.append (fun k ↦ EuclideanSpace.single k 1) w
        (Fin.cast (by omega) (eI (eI.symm x_1)).1)) r
    rw [h1]
  rw [heq_fun]
  exact hcomp

private noncomputable def minorAtPoly {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (I : Finset (Fin m)) (hI : I.card = n) :
    MvPolynomial (Fin m × Fin n) ℝ :=
  let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m × Fin n) ℝ) := Matrix.of fun r c ↦
    MvPolynomial.C ((x (eI c).1) r) + MvPolynomial.X ((eI c).1, r)
  M.det

private lemma eval_minorAtPoly_eq_det {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (I : Finset (Fin m)) (hI : I.card = n) (δ : Fin m × Fin n → ℝ) :
    let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
    MvPolynomial.eval δ (minorAtPoly x I hI) =
      (Matrix.of fun r (c : Fin n) ↦ (x (eI c).1) r + δ ((eI c).1, r)).det := by
  intro eI
  dsimp only [minorAtPoly]
  rw [RingHom.map_det]
  congr 1
  ext r c
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma minorAtPoly_ne_zero {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (I : Finset (Fin m)) (hI : I.card = n) :
    minorAtPoly x I hI ≠ 0 := by
  intro h0
  let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
  let δ : Fin m × Fin n → ℝ := fun p ↦ -(x p.1) p.2 +
    (if h : ∃ c : Fin n, (eI c).1 = p.1 ∧ c = p.2 then 1 else 0)
  have heval : MvPolynomial.eval δ (minorAtPoly x I hI) =
      (1 : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [eval_minorAtPoly_eq_det]
    congr 1
    ext r c
    rw [Matrix.of_apply, Matrix.one_apply]
    dsimp only [δ]
    by_cases hcr : c = r
    · subst hcr
      have hex : ∃ c' : Fin n, (eI c').1 = (eI c).1 ∧ c' = c := ⟨c, rfl, rfl⟩
      rw [dite_eq_left hex]
      ring_nf
      simp
    · have hnex : ¬ ∃ c' : Fin n, (eI c').1 = (eI c).1 ∧ c' = r := by
        rintro ⟨c', hc', rfl⟩
        have hc_eq : c' = c := eI.injective (Subtype.ext hc')
        exact hcr hc_eq.symm
      rw [dite_eq_right hnex]
      have hrc : r ≠ c := fun h ↦ hcr h.symm
      rw [ite_eq_right hrc]
      ring
  rw [h0, map_zero, Matrix.det_one] at heval
  exact zero_ne_one heval

private noncomputable def prodMinorAtPoly {n m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin m × Fin n) ℝ :=
  ∏ I ∈ (Finset.univ.powersetCard n (α := Fin m)).attach,
    minorAtPoly x I.1 (Finset.mem_powersetCard.mp I.2).2

private lemma prodMinorAtPoly_ne_zero {n m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) : prodMinorAtPoly x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun I _ ↦
    minorAtPoly_ne_zero x I.1 (Finset.mem_powersetCard.mp I.2).2

/-- **Full-Spark Density Perturbation**: for any `n` and `m`, every `m`-element family
`x : Fin m → EuclideanSpace ℝ (Fin n)` admits a full-spark perturbation `y` within any `ε > 0`
in `ℓ¹`-sum distance. -/
theorem exists_fullSparkFamily_within {n m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin m → EuclideanSpace ℝ (Fin n),
      IsFullSparkFamily y ∧ ∑ i : Fin m, ‖x i - y i‖ < ε := by
  classical
  let subSets := Finset.univ.powersetCard n (α := Fin m)
  have hP_eval_ne : ∃ δ : Fin m × Fin n → ℝ,
      MvPolynomial.eval δ (prodMinorAtPoly x) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact prodMinorAtPoly_ne_zero x
      (MvPolynomial.funext fun y ↦ by rw [hall y, map_zero])
  obtain ⟨δ₀, hδ₀⟩ := hP_eval_ne
  let Q : Polynomial ℝ :=
    MvPolynomial.eval₂ Polynomial.C (fun p ↦ Polynomial.C (δ₀ p) * Polynomial.X)
      (prodMinorAtPoly x)
  have hQ_eval (t : ℝ) :
      Polynomial.eval t Q = MvPolynomial.eval (fun p ↦ t * δ₀ p) (prodMinorAtPoly x) := by
    dsimp only [Q]
    induction prodMinorAtPoly x using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v hp =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, hp, map_mul, MvPolynomial.eval_X, mul_comm (δ₀ v) t]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 1) h0
    rw [Polynomial.eval_zero, hQ_eval] at h1
    simp only [one_mul] at h1
    exact hδ₀ h1
  let S : Set ℝ := (Q.roots.toFinset : Set ℝ)
  have hS_fin : S.Finite := Finset.finite_toSet _
  let M_norm : ℝ := ∑ i : Fin m, ‖WithLp.toLp 2 (fun r ↦ δ₀ (i, r))‖
  let r₀ : ℝ := ε / (2 * (M_norm + 1))
  have hr₀_pos : 0 < r₀ := div_pos hε (by positivity)
  have hIoo_inf : (Set.Ioo 0 r₀).Infinite := Set.Ioo_infinite hr₀_pos
  obtain ⟨t, ht_mem, ht_not⟩ := (hIoo_inf.sdiff hS_fin).nonempty
  have ht_pos : 0 < t := ht_mem.1
  have ht_lt : t < r₀ := ht_mem.2
  have hQt_ne : Polynomial.eval t Q ≠ 0 := by
    intro h0
    apply ht_not
    simp only [S, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hQ_ne).mpr h0
  let δ : Fin m × Fin n → ℝ := fun p ↦ t * δ₀ p
  have hP_t : MvPolynomial.eval δ (prodMinorAtPoly x) ≠ 0 := by
    rwa [← hQ_eval t]
  let y : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ x i + WithLp.toLp 2 (fun r ↦ δ (i, r))
  have hy_fs : IsFullSparkFamily y := by
    intro I hI
    have hminor_ne : MvPolynomial.eval δ (minorAtPoly x I hI) ≠ 0 := by
      have hP' := hP_t
      rw [prodMinorAtPoly, map_prod] at hP'
      exact Finset.prod_ne_zero_iff.mp hP'
        ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩ (Finset.mem_attach _ _)
    let eI : Fin n ≃ I := (Finset.orderIsoOfFin I hI).toEquiv
    let M : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r (c : Fin n) ↦ (y (eI c).1) r
    have hdet_ne : M.det ≠ 0 := by
      rwa [eval_minorAtPoly_eq_det] at hminor_ne
    have hcols_li : LinearIndependent ℝ M.col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne
    have hsub_li : LinearIndependent ℝ (fun c : Fin n ↦ y (eI c).1) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha c
      have ha' : ∑ c' : Fin n, a c' • M.col c' = 0 := by
        ext r
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) ha
        simpa [M, Matrix.col_apply, Matrix.of_apply] using hcoord
      exact Fintype.linearIndependent_iff.mp hcols_li a ha' c
    have hcomp := hsub_li.comp eI.symm eI.symm.injective
    have heq : (fun idx : I ↦ y idx.1) = (fun c ↦ y (eI c).1) ∘ eI.symm := by
      ext idx r
      simp
    rwa [heq]
  refine ⟨y, hy_fs, ?_⟩
  have hsum_eq : ∑ i : Fin m, ‖x i - y i‖ = t * M_norm := by
    have hterm (i : Fin m) : ‖x i - y i‖ = t * ‖WithLp.toLp 2 (fun r ↦ δ₀ (i, r))‖ := by
      have heq : x i - y i = -(t • WithLp.toLp 2 (fun r ↦ δ₀ (i, r))) := by
        ext r; simp [y, δ]
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  rw [hsum_eq]
  have hM_nn : 0 ≤ M_norm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc t * M_norm ≤ r₀ * M_norm := mul_le_mul_of_nonneg_right ht_lt.le hM_nn
    _ = ε * (M_norm / (2 * (M_norm + 1))) := by simp only [r₀]; ring
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]
        linarith
    _ = ε := mul_one ε

end FullSparkPoly

end Papers.arxiv_2301_03520
