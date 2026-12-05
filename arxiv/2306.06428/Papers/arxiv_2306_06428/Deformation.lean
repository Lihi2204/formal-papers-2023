module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Nijenhuis
   operators on Leibniz algebras", arXiv:2306.06428, https://arxiv.org/abs/2306.06428, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06428.Cohomology
public import Papers.arxiv_2306_06428.BasicsAndExamples
public import PaperLib.Algebra.Lie.Frobenius.Deformation

import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Formal One-Parameter Deformations and Rigidity of Nijenhuis Left Leibniz Algebras

This module formalizes Section 5 of Bibhash Mondal and Ripan Saha, *Nijenhuis operators on Leibniz
algebras* (`arXiv:2306.06428v1`), generalized to Nijenhuis left Leibniz algebras over any
commutative ring `R`:

1. **Formal deformations**: `IsFormalDeformation`, `isFormalDeformation_iff_formalSeriesModule`,
   `FormalDeformationAlgebra`, and `(trivialBracketSeries R L, trivialOpSeries N)`.
2. **Infinitesimal and order-`m` `2`-cocycles**: `nlaD2_eq_zero_of_vanish_lt`, specialization at
   `m = 1` to `(μ 1, Nt 1)`, and `IsFormalDeformation.infinitesimalClass`.
3. **Formal isomorphisms and equivalence**: `IsFormalIsomorphism`, Cauchy inverse `invSeries`,
   `IsFormalIsomorphism.toNijenhuisLeibnizEquiv`, `FormalDeformationEquiv`, and conjugation
   stability `IsFormalDeformation.conj`.
4. **Cohomology invariance and rigidity**: coboundary formulas for equivalent infinitesimals,
   `IsRigid`, `isRigid_of_subsingleton_nlaCohomology_two`, and witnesses on `DemirLeibniz ℝ`.

## Main declarations

- `IsFormalDeformation`, `isFormalDeformation_iff_formalSeriesModule`, `FormalDeformationAlgebra`,
  `FormalDeformationAlgebra.isNijenhuisOp_deformedSeriesOp`, `isFormalDeformation_trivial`.
- `IsFormalDeformation.nlaD2_eq_zero_of_vanish_lt`, `d2_infinitesimal_bracket_eq_zero`,
  `infinitesimal_op_cocycle_eq_zero`, `nlaD2_infinitesimal_eq_zero`, `infinitesimalClass`.
- `IsFormalIsomorphism`, `isFormalIsomorphism_iff_formalSeriesModule`, `invSeries`,
  `IsFormalIsomorphism.toNijenhuisLeibnizEquiv`, `FormalDeformationEquiv`,
  `IsFormalDeformation.conj`, `FormalDeformationEquiv.infinitesimalClass_eq`.
- `IsRigid`, `isRigid_of_subsingleton_nlaCohomology_two`,
  `DemirLeibniz.formalDeformation_shift_witness`, `DemirLeibniz.shearedDeformation_witness`,
  `DemirLeibniz.not_isFormalDeformation_matOp_linear`.

## Source correspondence

- `main.tex`, `\label{chap5}`, `\label{deform 1}`, `\label{deform 2}`
  (lines 511–529): `IsFormalDeformation`, `isFormalDeformation_iff_formalSeriesModule`,
  `FormalDeformationAlgebra`, `isFormalDeformation_trivial`.
- `main.tex`, `\label{chap5}` (lines 530–558):
  `IsFormalDeformation.d2_infinitesimal_bracket_eq_zero`, `infinitesimal_op_cocycle_eq_zero`,
  `nlaD2_infinitesimal_eq_zero`, `infinitesimal_mem_nlaCocycles`, `infinitesimalClass`.
- `main.tex`, `\label{deform 3}`, `\label{deform 4}` (lines 560–571):
  `IsFormalIsomorphism`, `isFormalIsomorphism_iff_formalSeriesModule`, `invSeries`,
  `IsFormalIsomorphism.toNijenhuisLeibnizEquiv`, `FormalDeformationEquiv`.
- `main.tex`, `\label{thm 4}` (lines 573–584):
  `IsFormalIsomorphism.infinitesimal_bracket_sub_eq_d1`, `infinitesimal_op_sub_eq_neg_curriedPhi1`,
  `infinitesimal_sub_eq_nlaD1`, `FormalDeformationEquiv.infinitesimalClass_eq`.
- `main.tex`, `\label{chap5}` (lines 586–603): `IsRigid`,
  `isRigid_of_subsingleton_nlaCohomology_two`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06428

open PowerSeries Finset.HasAntidiagonal

universe u v

/-! ### Private Cauchy-product and truncation helpers on `FormalSeriesModule` -/

section SeriesHelpers

variable {R : Type u} {M N : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

private lemma coeff_seriesLinearMap_congr_of_le (φ : ℕ → (M →ₗ[R] N))
    {x x' : FormalSeriesModule R M} {K n : ℕ} (hn : n ≤ K)
    (hx : ∀ k ≤ K, x.coeff k = x'.coeff k) :
    (FormalSeriesModule.seriesLinearMap φ x).coeff n =
      (FormalSeriesModule.seriesLinearMap φ x').coeff n := by
  simp only [FormalSeriesModule.coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have := mem_antidiagonal.mp hij; rw [hx ij.2 (by omega)]

private lemma eq_zero_of_inl_one {F : FormalSeriesModule R M →ₗ[R⟦X⟧] FormalSeriesModule R N}
    (hinl : ∀ u : M, F (FormalSeriesModule.inl u) = 0)
    (htrunc : ∀ (n : ℕ) (x : FormalSeriesModule R M),
      (F x).coeff n = (F (FormalSeriesModule.trunc n x)).coeff n)
    (x : FormalSeriesModule R M) : F x = 0 :=
  FormalSeriesModule.ext fun n ↦ by
    rw [htrunc n x, FormalSeriesModule.trunc_def, map_sum]; simp [hinl]

private lemma eq_zero_of_inl_two
    {F : FormalSeriesModule R M →ₗ[R⟦X⟧] FormalSeriesModule R M →ₗ[R⟦X⟧] FormalSeriesModule R N}
    (hinl : ∀ u v : M, F (FormalSeriesModule.inl u) (FormalSeriesModule.inl v) = 0)
    (htrunc : ∀ (n : ℕ) (x y : FormalSeriesModule R M),
      (F x y).coeff n = (F (FormalSeriesModule.trunc n x) (FormalSeriesModule.trunc n y)).coeff n)
    (x y : FormalSeriesModule R M) : F x y = 0 :=
  FormalSeriesModule.ext fun n ↦ by
    rw [htrunc n x y, FormalSeriesModule.trunc_def, FormalSeriesModule.trunc_def,
      map_sum F, LinearMap.sum_apply]
    have h0 : ∑ i ∈ Finset.range (n + 1),
        (F ((PowerSeries.X : R⟦X⟧) ^ i • FormalSeriesModule.inl (x.coeff i)))
          (∑ j ∈ Finset.range (n + 1),
            (PowerSeries.X : R⟦X⟧) ^ j • FormalSeriesModule.inl (y.coeff j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_sum]
      exact smul_eq_zero_of_right _
        (Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hinl, smul_zero])
    rw [h0, FormalSeriesModule.coeff_zero]

private lemma coeff_formalBracket_inl_left (μ : ℕ → (M →ₗ[R] M →ₗ[R] M))
    (u : M) (y : FormalSeriesModule R M) (n : ℕ) :
    (FormalSeriesModule.formalBracket μ (FormalSeriesModule.inl u) y).coeff n =
      ∑ ij ∈ antidiagonal n, μ ij.1 u (y.coeff ij.2) := by
  rw [FormalSeriesModule.coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb _ ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single pb.1]
  · simp
  · intro k hk _; rw [Finset.mem_range_succ_iff] at hk; simp [show pb.1 - k ≠ 0 by omega]
  · simp

private lemma coeff_formalBracket_inl_right (μ : ℕ → (M →ₗ[R] M →ₗ[R] M))
    (x : FormalSeriesModule R M) (v : M) (n : ℕ) :
    (FormalSeriesModule.formalBracket μ x (FormalSeriesModule.inl v)).coeff n =
      ∑ ij ∈ antidiagonal n, μ ij.1 (x.coeff ij.2) v := by
  rw [FormalSeriesModule.coeff_formalBracket, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single n]
  · simp
  · intro k hk _; rw [Finset.mem_range_succ_iff] at hk; simp [show n - k ≠ 0 by omega]
  · simp

private lemma sum_antidiagonal_snd_eq_fst {A : Type*} [AddCommMonoid A] (n : ℕ)
    (f : ℕ → ℕ → ℕ → A) :
    (∑ im ∈ antidiagonal n, ∑ jk ∈ antidiagonal im.2, f im.1 jk.1 jk.2) =
      ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, f ij.1 ij.2 pk.2 :=
  (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n f).symm

private lemma inl_smul_eq_C_smul (c : R) (x : M) :
    FormalSeriesModule.inl (R := R) (c • x) = PowerSeries.C c • FormalSeriesModule.inl x := by
  ext k; rw [FormalSeriesModule.coeff_smul_inl]
  by_cases hk : k = 0 <;> simp [hk, PowerSeries.coeff_C]

end SeriesHelpers

/-! ### Formal one-parameter deformations of Nijenhuis left Leibniz algebras -/

section FormalDeformation

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A formal one-parameter deformation of a Nijenhuis left Leibniz `R`-algebra `(L, N)` consists of
power-series coefficient sequences `μ : ℕ → (L →ₗ[R] L →ₗ[R] L)` and `Nt : ℕ → (L →ₗ[R] L)` with
`(μ 0, Nt 0) = (bracketBil R L, N)` satisfying the Cauchy-product left Leibniz and Nijenhuis
operator identities in every degree `n : ℕ`. -/
structure IsFormalDeformation (N : L →ₗ[R] L)
    (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L)) : Prop where
  /-- Degree-zero bracket equals the undeformed bracket `LeftLeibnizAlgebra.bracketBil R L`. -/
  zero_bracket : μ 0 = LeftLeibnizAlgebra.bracketBil R L
  /-- Degree-zero operator equals `N`. -/
  zero_op : Nt 0 = N
  /-- Cauchy-product left Leibniz identity in every degree `n`. -/
  leibniz : ∀ (n : ℕ) (x y z : L),
    ∑ ij ∈ antidiagonal n, μ ij.1 x (μ ij.2 y z) =
      ∑ ij ∈ antidiagonal n, μ ij.1 (μ ij.2 x y) z + ∑ ij ∈ antidiagonal n, μ ij.1 y (μ ij.2 x z)
  /-- Cauchy-product Nijenhuis operator identity in every degree `n`. -/
  nijenhuis : ∀ (n : ℕ) (u v : L),
    ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, μ ij.1 (Nt ij.2 u) (Nt pk.2 v) =
      ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (μ ij.2 (Nt pk.2 u) v) +
        ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (μ ij.2 u (Nt pk.2 v)) -
        ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (Nt ij.2 (μ pk.2 u v))

/-- Unfolding characterization of `IsFormalDeformation`. -/
@[simp, grind =] theorem isFormalDeformation_iff (N : L →ₗ[R] L)
    (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L)) :
    IsFormalDeformation N μ Nt ↔
      μ 0 = LeftLeibnizAlgebra.bracketBil R L ∧ Nt 0 = N ∧
        (∀ (n : ℕ) (x y z : L),
          ∑ ij ∈ antidiagonal n, μ ij.1 x (μ ij.2 y z) =
            ∑ ij ∈ antidiagonal n, μ ij.1 (μ ij.2 x y) z +
              ∑ ij ∈ antidiagonal n, μ ij.1 y (μ ij.2 x z)) ∧
        (∀ (n : ℕ) (u v : L),
          ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, μ ij.1 (Nt ij.2 u) (Nt pk.2 v) =
            ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (μ ij.2 (Nt pk.2 u) v) +
              ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (μ ij.2 u (Nt pk.2 v)) -
              ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (Nt ij.2 (μ pk.2 u v))) :=
  ⟨fun h ↦ ⟨h.zero_bracket, h.zero_op, h.leibniz, h.nijenhuis⟩,
   fun ⟨hb, ho, hl, hn⟩ ↦ ⟨hb, ho, hl, hn⟩⟩

/-- In degree `n = 0`, `IsFormalDeformation N μ Nt` implies `IsNijenhuisOp N`. -/
theorem IsFormalDeformation.isNijenhuisOp_base {N : L →ₗ[R] L}
    {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt : ℕ → (L →ₗ[R] L)}
    (hDef : IsFormalDeformation N μ Nt) : IsNijenhuisOp N := by
  rw [isNijenhuisOp_iff]; intro u v
  have h0 := hDef.nijenhuis 0 u v
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
    Nat.sub_zero, hDef.zero_bracket, hDef.zero_op, LeftLeibnizAlgebra.bracketBil_apply] at h0
  rw [h0, ← map_add, ← map_sub]

/-- `IsFormalDeformation N μ Nt` is equivalent to `(μ 0, Nt 0) = (bracketBil R L, N)` together with
`FormalSeriesModule.formalBracket μ` and `FormalSeriesModule.seriesLinearMap Nt` satisfying the
left Leibniz and Nijenhuis operator identities on `FormalSeriesModule R L`. -/
theorem isFormalDeformation_iff_formalSeriesModule (N : L →ₗ[R] L)
    (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L)) :
    IsFormalDeformation N μ Nt ↔
      μ 0 = LeftLeibnizAlgebra.bracketBil R L ∧ Nt 0 = N ∧
        (∀ x y z : FormalSeriesModule R L,
          FormalSeriesModule.formalBracket μ x (FormalSeriesModule.formalBracket μ y z) =
            FormalSeriesModule.formalBracket μ (FormalSeriesModule.formalBracket μ x y) z +
              FormalSeriesModule.formalBracket μ y (FormalSeriesModule.formalBracket μ x z)) ∧
        (∀ x y : FormalSeriesModule R L,
          FormalSeriesModule.formalBracket μ
              (FormalSeriesModule.seriesLinearMap Nt x)
              (FormalSeriesModule.seriesLinearMap Nt y) =
            FormalSeriesModule.seriesLinearMap Nt
              (FormalSeriesModule.formalBracket μ (FormalSeriesModule.seriesLinearMap Nt x) y +
                FormalSeriesModule.formalBracket μ x (FormalSeriesModule.seriesLinearMap Nt y) -
                FormalSeriesModule.seriesLinearMap Nt
                  (FormalSeriesModule.formalBracket μ x y))) := by
  set B := FormalSeriesModule.formalBracket μ
  set T := FormalSeriesModule.seriesLinearMap Nt
  have hL_inl (x y z : L) (n : ℕ) :
      (B (FormalSeriesModule.inl x)
          (B (FormalSeriesModule.inl y) (FormalSeriesModule.inl z))).coeff n =
        ∑ ij ∈ antidiagonal n, μ ij.1 x (μ ij.2 y z) := by
    rw [coeff_formalBracket_inl_left]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_formalBracket_inl]
  have hM_inl (x y z : L) (n : ℕ) :
      (B (B (FormalSeriesModule.inl x) (FormalSeriesModule.inl y))
          (FormalSeriesModule.inl z)).coeff n =
        ∑ ij ∈ antidiagonal n, μ ij.1 (μ ij.2 x y) z := by
    rw [coeff_formalBracket_inl_right]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_formalBracket_inl]
  have hN_lhs (u v : L) (n : ℕ) :
      (B (T (FormalSeriesModule.inl u)) (T (FormalSeriesModule.inl v))).coeff n =
        ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, μ ij.1 (Nt ij.2 u) (Nt pk.2 v) := by
    rw [FormalSeriesModule.coeff_formalBracket]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [FormalSeriesModule.coeff_seriesLinearMap_inl,
        FormalSeriesModule.coeff_seriesLinearMap_inl]
  have hN_r1 (u v : L) (n : ℕ) :
      (T (B (T (FormalSeriesModule.inl u)) (FormalSeriesModule.inl v))).coeff n =
        ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (μ ij.2 (Nt pk.2 u) v) := by
    rw [FormalSeriesModule.coeff_seriesLinearMap]
    refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans
      (sum_antidiagonal_snd_eq_fst n fun i j k ↦ Nt i (μ j (Nt k u) v))
    rw [coeff_formalBracket_inl_right, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_seriesLinearMap_inl]
  have hN_r2 (u v : L) (n : ℕ) :
      (T (B (FormalSeriesModule.inl u) (T (FormalSeriesModule.inl v)))).coeff n =
        ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (μ ij.2 u (Nt pk.2 v)) := by
    rw [FormalSeriesModule.coeff_seriesLinearMap]
    refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans
      (sum_antidiagonal_snd_eq_fst n fun i j k ↦ Nt i (μ j u (Nt k v)))
    rw [coeff_formalBracket_inl_left, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_seriesLinearMap_inl]
  have hN_r3 (u v : L) (n : ℕ) :
      (T (T (B (FormalSeriesModule.inl u) (FormalSeriesModule.inl v)))).coeff n =
        ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, Nt ij.1 (Nt ij.2 (μ pk.2 u v)) := by
    rw [FormalSeriesModule.coeff_seriesLinearMap]
    refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans
      (sum_antidiagonal_snd_eq_fst n fun i j k ↦ Nt i (Nt j (μ k u v)))
    rw [FormalSeriesModule.coeff_seriesLinearMap, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_formalBracket_inl]
  constructor
  · intro hDef
    refine ⟨hDef.zero_bracket, hDef.zero_op, fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · have hinl_x (u : L) (q r : FormalSeriesModule R L) :
          B (FormalSeriesModule.inl u) (B q r) -
            (B (B (FormalSeriesModule.inl u) q) r +
              B q (B (FormalSeriesModule.inl u) r)) = 0 := by
        let Fu : FormalSeriesModule R L →ₗ[R⟦X⟧]
            FormalSeriesModule R L →ₗ[R⟦X⟧] FormalSeriesModule R L :=
          LinearMap.mk₂ R⟦X⟧
            (fun a b ↦ B (FormalSeriesModule.inl u) (B a b) -
              (B (B (FormalSeriesModule.inl u) a) b + B a (B (FormalSeriesModule.inl u) b)))
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
            (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
            (fun _ _ _ ↦ by simp only [map_add]; abel)
            (fun _ _ _ ↦ by simp only [map_smul, smul_add, smul_sub])
        refine eq_zero_of_inl_two (F := Fu) (fun v w ↦ FormalSeriesModule.ext fun n ↦ ?_)
          (fun n a b ↦ ?_) q r
        · simp only [Fu, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub,
            FormalSeriesModule.coeff_add, hL_inl, hM_inl, hDef.leibniz n u v w, sub_self,
            FormalSeriesModule.coeff_zero]
        · simp only [Fu, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub,
            FormalSeriesModule.coeff_add]
          rw [FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl (fun _ _ ↦ rfl)
              (fun _ hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le hk
                (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj a).symm)
                (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj b).symm)),
            FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
              (fun _ hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le hk (fun _ _ ↦ rfl)
                (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj a).symm))
              (fun _ hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk b).symm),
            FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
              (fun _ hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk a).symm)
              (fun _ hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le hk (fun _ _ ↦ rfl)
                (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj b).symm))]
      let Gyz : FormalSeriesModule R L →ₗ[R⟦X⟧] FormalSeriesModule R L :=
        { toFun := fun a ↦ B a (B y z) - (B (B a y) z + B y (B a z))
          map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun _ _ ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_sub] }
      refine sub_eq_zero.mp (eq_zero_of_inl_one (F := Gyz) (fun u ↦ hinl_x u y z) (fun n a ↦ ?_) x)
      simp only [Gyz, LinearMap.coe_mk, AddHom.coe_mk, FormalSeriesModule.coeff_sub,
        FormalSeriesModule.coeff_add]
      rw [FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
          (fun _ hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk a).symm) (fun _ _ ↦ rfl),
        FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
          (fun _ hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le hk
            (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj a).symm) (fun _ _ ↦ rfl))
          (fun _ _ ↦ rfl),
        FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl (fun _ _ ↦ rfl)
          (fun _ hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le hk
            (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj a).symm) (fun _ _ ↦ rfl))]
    · let F : FormalSeriesModule R L →ₗ[R⟦X⟧]
          FormalSeriesModule R L →ₗ[R⟦X⟧] FormalSeriesModule R L :=
        LinearMap.mk₂ R⟦X⟧
          (fun a b ↦ B (T a) (T b) - T (B (T a) b + B a (T b) - T (B a b)))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, map_sub]; abel)
          (fun _ _ _ ↦ by
            simp only [map_smul, LinearMap.smul_apply, map_add, map_sub, smul_add, smul_sub])
          (fun _ _ _ ↦ by simp only [map_add, map_sub]; abel)
          (fun _ _ _ ↦ by simp only [map_smul, map_add, map_sub, smul_add, smul_sub])
      refine sub_eq_zero.mp (eq_zero_of_inl_two (F := F) (fun u v ↦ ?_) (fun n a b ↦ ?_) x y)
      · refine FormalSeriesModule.ext fun n ↦ ?_
        simp only [F, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub, map_sub, map_add,
          FormalSeriesModule.coeff_add, hN_lhs, hN_r1, hN_r2, hN_r3, hDef.nijenhuis n u v,
          sub_self, FormalSeriesModule.coeff_zero]
      · simp only [F, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub, map_sub, map_add,
          FormalSeriesModule.coeff_add]
        have hT (z : FormalSeriesModule R L) (k : ℕ) (hk : k ≤ n) :
            (T z).coeff k = (T (FormalSeriesModule.trunc n z)).coeff k :=
          coeff_seriesLinearMap_congr_of_le Nt le_rfl
            (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) z).symm)
        rw [FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl (hT a) (hT b),
          coeff_seriesLinearMap_congr_of_le Nt le_rfl fun _ hk ↦
            FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
              (fun j hj ↦ hT a j (hj.trans hk))
              (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) b).symm),
          coeff_seriesLinearMap_congr_of_le Nt le_rfl fun _ hk ↦
            FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
              (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) a).symm)
              (fun j hj ↦ hT b j (hj.trans hk)),
          coeff_seriesLinearMap_congr_of_le Nt le_rfl fun _ hk ↦
            coeff_seriesLinearMap_congr_of_le Nt le_rfl fun _ hj ↦
              FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
                (fun _ hi ↦ (FormalSeriesModule.coeff_trunc_of_le ((hi.trans hj).trans hk) a).symm)
                (fun _ hi ↦ (FormalSeriesModule.coeff_trunc_of_le ((hi.trans hj).trans hk) b).symm)]
  · rintro ⟨hb, ho, hleib, hnij⟩
    refine ⟨hb, ho, fun n x y z ↦ ?_, fun n u v ↦ ?_⟩
    · simpa only [FormalSeriesModule.coeff_add, hL_inl, hM_inl] using congrArg (fun s ↦ s.coeff n)
        (hleib (FormalSeriesModule.inl x) (FormalSeriesModule.inl y) (FormalSeriesModule.inl z))
    · simpa only [map_sub, map_add, FormalSeriesModule.coeff_sub, FormalSeriesModule.coeff_add,
        hN_lhs, hN_r1, hN_r2, hN_r3] using
        congrArg (fun s ↦ s.coeff n) (hnij (FormalSeriesModule.inl u) (FormalSeriesModule.inl v))

variable (R L) in
/-- The trivial formal bracket series `0 ↦ LeftLeibnizAlgebra.bracketBil R L`, `n + 1 ↦ 0`. -/
def trivialBracketSeries : ℕ → (L →ₗ[R] L →ₗ[R] L)
  | 0 => LeftLeibnizAlgebra.bracketBil R L
  | _ + 1 => 0

@[simp] theorem trivialBracketSeries_zero :
    trivialBracketSeries R L 0 = LeftLeibnizAlgebra.bracketBil R L := rfl

@[simp] theorem trivialBracketSeries_succ (n : ℕ) : trivialBracketSeries R L (n + 1) = 0 := rfl

/-- The trivial formal operator series `0 ↦ N`, `n + 1 ↦ 0`. -/
def trivialOpSeries (N : L →ₗ[R] L) : ℕ → (L →ₗ[R] L)
  | 0 => N
  | _ + 1 => 0

@[simp] theorem trivialOpSeries_zero (N : L →ₗ[R] L) : trivialOpSeries N 0 = N := rfl

@[simp] theorem trivialOpSeries_succ (N : L →ₗ[R] L) (n : ℕ) : trivialOpSeries N (n + 1) = 0 := rfl

/-- When `hN : IsNijenhuisOp N`, `(trivialBracketSeries R L, trivialOpSeries N)` satisfies
`IsFormalDeformation`. -/
theorem isFormalDeformation_trivial {N : L →ₗ[R] L} (hN : IsNijenhuisOp N) :
    IsFormalDeformation N (trivialBracketSeries R L) (trivialOpSeries N) where
  zero_bracket := rfl
  zero_op := rfl
  leibniz n x y z := by
    cases n with
    | zero =>
      simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
        Nat.sub_zero, trivialBracketSeries_zero, LeftLeibnizAlgebra.bracketBil_apply]
      exact leibniz_lie x y z
    | succ n =>
      have hsum (G : (L →ₗ[R] L →ₗ[R] L) → (L →ₗ[R] L →ₗ[R] L) → L)
          (hG1 : ∀ α, G 0 α = 0) (hG2 : ∀ α, G α 0 = 0) :
          ∑ ij ∈ antidiagonal (n + 1),
            G (trivialBracketSeries R L ij.1) (trivialBracketSeries R L ij.2) = 0 :=
        Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ by
          have := mem_antidiagonal.mp hab
          cases a with
          | zero => cases b with | zero => omega | succ _ => exact hG2 _
          | succ _ => exact hG1 _
      rw [hsum (fun α β ↦ α x (β y z)) (fun _ ↦ by simp) (fun _ ↦ by simp),
        hsum (fun α β ↦ α (β x y) z) (fun _ ↦ by simp) (fun _ ↦ by simp),
        hsum (fun α β ↦ α y (β x z)) (fun _ ↦ by simp) (fun _ ↦ by simp), add_zero]
  nijenhuis n u v := by
    cases n with
    | zero =>
      simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
        Nat.sub_zero, trivialBracketSeries_zero, trivialOpSeries_zero,
        LeftLeibnizAlgebra.bracketBil_apply]
      rw [hN.map_lie_eq u v, map_sub, map_add]
    | succ n =>
      have htri (G : ℕ → ℕ → ℕ → L) (hG : ∀ i j k, i + j + k = n + 1 → G i j k = 0) :
          ∑ pk ∈ antidiagonal (n + 1), ∑ ij ∈ antidiagonal pk.1, G ij.1 ij.2 pk.2 = 0 :=
        Finset.sum_eq_zero fun pk hpk ↦ Finset.sum_eq_zero fun ij hij ↦ by
          have := mem_antidiagonal.mp hpk; have := mem_antidiagonal.mp hij
          exact hG ij.1 ij.2 pk.2 (by omega)
      let b₀ := trivialBracketSeries R L; let N₀ := trivialOpSeries N
      rw [htri (fun i j k ↦ b₀ i (N₀ j u) (N₀ k v))
          (fun i j k _ ↦ by cases i <;> cases j <;> cases k <;> first | omega | simp [b₀, N₀]),
        htri (fun i j k ↦ N₀ i (b₀ j (N₀ k u) v))
          (fun i j k _ ↦ by cases i <;> cases j <;> cases k <;> first | omega | simp [b₀, N₀]),
        htri (fun i j k ↦ N₀ i (b₀ j u (N₀ k v)))
          (fun i j k _ ↦ by cases i <;> cases j <;> cases k <;> first | omega | simp [b₀, N₀]),
        htri (fun i j k ↦ N₀ i (N₀ j (b₀ k u v)))
          (fun i j k _ ↦ by cases i <;> cases j <;> cases k <;> first | omega | simp [b₀, N₀]),
        add_zero, sub_zero]

end FormalDeformation

/-- Bundled `R⟦X⟧`-Nijenhuis left Leibniz algebra attached to a formal one-parameter deformation
`hDef : IsFormalDeformation N μ Nt`, wrapping `FormalSeriesModule R L`. -/
@[ext]
structure FormalDeformationAlgebra {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] {N : L →ₗ[R] L} {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    {Nt : ℕ → (L →ₗ[R] L)} (hDef : IsFormalDeformation N μ Nt) where
  /-- Underlying formal power series in `FormalSeriesModule R L`. -/
  val : FormalSeriesModule R L

namespace FormalDeformationAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {N : L →ₗ[R] L} {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt : ℕ → (L →ₗ[R] L)}

/-- Underlying equivalence `FormalDeformationAlgebra hDef ≃ FormalSeriesModule R L`. -/
def valEquiv (hDef : IsFormalDeformation N μ Nt) :
    FormalDeformationAlgebra hDef ≃ FormalSeriesModule R L :=
  ⟨val, fun s ↦ ⟨s⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `AddCommGroup` structure on `FormalDeformationAlgebra hDef`. -/
instance instAddCommGroup {hDef : IsFormalDeformation N μ Nt} :
    AddCommGroup (FormalDeformationAlgebra hDef) := (valEquiv hDef).addCommGroup

/-- `Inhabited` instance on `FormalDeformationAlgebra hDef`. -/
instance instInhabited {hDef : IsFormalDeformation N μ Nt} :
    Inhabited (FormalDeformationAlgebra hDef) := ⟨0⟩

/-- `Module R⟦X⟧` structure on `FormalDeformationAlgebra hDef` via Cauchy scalar multiplication. -/
noncomputable instance instModule {hDef : IsFormalDeformation N μ Nt} :
    Module R⟦X⟧ (FormalDeformationAlgebra hDef) :=
  { valEquiv hDef with map_add' _ _ := rfl :
      FormalDeformationAlgebra hDef ≃+ FormalSeriesModule R L }.module R⟦X⟧

@[simp] theorem zero_val {hDef : IsFormalDeformation N μ Nt} :
    (0 : FormalDeformationAlgebra hDef).val = 0 := rfl
@[simp] theorem add_val {hDef : IsFormalDeformation N μ Nt}
    (x y : FormalDeformationAlgebra hDef) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val {hDef : IsFormalDeformation N μ Nt}
    (x : FormalDeformationAlgebra hDef) : (-x).val = -x.val := rfl
@[simp] theorem sub_val {hDef : IsFormalDeformation N μ Nt}
    (x y : FormalDeformationAlgebra hDef) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val {hDef : IsFormalDeformation N μ Nt} (r : R⟦X⟧)
    (x : FormalDeformationAlgebra hDef) : (r • x).val = r • x.val := rfl

/-- Canonical `R⟦X⟧`-linear equivalence
`FormalDeformationAlgebra hDef ≃ₗ[R⟦X⟧] FormalSeriesModule R L`. -/
noncomputable def valLinearEquiv (hDef : IsFormalDeformation N μ Nt) :
    FormalDeformationAlgebra hDef ≃ₗ[R⟦X⟧] FormalSeriesModule R L :=
  { valEquiv hDef with map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Canonical `R⟦X⟧`-linear equivalence
`FormalSeriesModule R L ≃ₗ[R⟦X⟧] FormalDeformationAlgebra hDef`. -/
noncomputable def ofVal (hDef : IsFormalDeformation N μ Nt) :
    FormalSeriesModule R L ≃ₗ[R⟦X⟧] FormalDeformationAlgebra hDef := (valLinearEquiv hDef).symm

@[simp] theorem valLinearEquiv_apply (hDef : IsFormalDeformation N μ Nt)
    (x : FormalDeformationAlgebra hDef) : valLinearEquiv hDef x = x.val := rfl
@[simp] theorem ofVal_val (hDef : IsFormalDeformation N μ Nt)
    (x : FormalDeformationAlgebra hDef) : ofVal hDef x.val = x := rfl
@[simp] theorem val_ofVal (hDef : IsFormalDeformation N μ Nt)
    (s : FormalSeriesModule R L) : (ofVal hDef s).val = s := rfl

/-- Deformed formal bracket on `FormalDeformationAlgebra hDef`. -/
noncomputable instance instBracket {hDef : IsFormalDeformation N μ Nt} :
    Bracket (FormalDeformationAlgebra hDef) (FormalDeformationAlgebra hDef) where
  bracket x y := ⟨FormalSeriesModule.formalBracket μ x.val y.val⟩

@[simp, grind =] theorem lie_val {hDef : IsFormalDeformation N μ Nt}
    (x y : FormalDeformationAlgebra hDef) :
    ⁅x, y⁆.val = FormalSeriesModule.formalBracket μ x.val y.val := rfl

/-- `FormalDeformationAlgebra hDef` is a left Leibniz ring under `formalBracket μ`. -/
noncomputable instance instLeftLeibnizRing {hDef : IsFormalDeformation N μ Nt} :
    LeftLeibnizRing (FormalDeformationAlgebra hDef) where
  add_lie x y z := FormalDeformationAlgebra.ext <|
    LinearMap.map_add₂ (FormalSeriesModule.formalBracket μ) x.val y.val z.val
  lie_add x y z := FormalDeformationAlgebra.ext <|
    map_add (FormalSeriesModule.formalBracket μ x.val) y.val z.val
  leibniz_lie x y z := FormalDeformationAlgebra.ext <|
    ((isFormalDeformation_iff_formalSeriesModule N μ Nt).mp hDef).2.2.1 x.val y.val z.val

/-- `FormalDeformationAlgebra hDef` is a left Leibniz `R⟦X⟧`-algebra. -/
noncomputable instance instLeftLeibnizAlgebra {hDef : IsFormalDeformation N μ Nt} :
    LeftLeibnizAlgebra R⟦X⟧ (FormalDeformationAlgebra hDef) where
  smul_lie r x y := FormalDeformationAlgebra.ext <|
    LinearMap.map_smul₂ (FormalSeriesModule.formalBracket μ) r x.val y.val
  lie_smul r x y := FormalDeformationAlgebra.ext <|
    map_smul (FormalSeriesModule.formalBracket μ x.val) r y.val

/-- The deformed `R⟦X⟧`-linear operator `seriesLinearMap Nt` on `FormalDeformationAlgebra hDef`. -/
noncomputable def deformedSeriesOp (hDef : IsFormalDeformation N μ Nt) :
    FormalDeformationAlgebra hDef →ₗ[R⟦X⟧] FormalDeformationAlgebra hDef :=
  ((ofVal hDef).toLinearMap.comp (FormalSeriesModule.seriesLinearMap Nt)).comp
    (valLinearEquiv hDef).toLinearMap

@[simp, grind =] theorem deformedSeriesOp_val (hDef : IsFormalDeformation N μ Nt)
    (x : FormalDeformationAlgebra hDef) :
    (deformedSeriesOp hDef x).val = FormalSeriesModule.seriesLinearMap Nt x.val := rfl

/-- `deformedSeriesOp hDef` is a Nijenhuis operator on `FormalDeformationAlgebra hDef`. -/
theorem isNijenhuisOp_deformedSeriesOp (hDef : IsFormalDeformation N μ Nt) :
    IsNijenhuisOp (deformedSeriesOp hDef) := by
  rw [isNijenhuisOp_iff]
  exact fun x y ↦ FormalDeformationAlgebra.ext <|
    ((isFormalDeformation_iff_formalSeriesModule N μ Nt).mp hDef).2.2.2 x.val y.val

end FormalDeformationAlgebra

/-! ### Infinitesimal `2`-cocycle and higher-order cocycle lemma -/

section InfinitesimalCocycle

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {N : L →ₗ[R] L} {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt : ℕ → (L →ₗ[R] L)}

private lemma sum_antidiagonal_two_of_vanish {A : Type*} [AddCommMonoid A]
    {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ → A)
    (hvan : ∀ i j : ℕ, i + j = m → 1 ≤ i → i < m → f i j = 0) :
    ∑ ij ∈ antidiagonal m, f ij.1 ij.2 = f 0 m + f m 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']; dsimp only
  have hmid : ∑ k ∈ Finset.range d, f (k + 1) (d + 1 - (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact hvan (k + 1) (d + 1 - (k + 1)) (by omega) (by omega) (by omega)
  rw [hmid, zero_add, Nat.sub_zero]

private lemma sum_antidiagonal_three_of_vanish {A : Type*} [AddCommMonoid A]
    {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ → ℕ → A)
    (hvan : ∀ i j k : ℕ, i + j + k = m →
      (1 ≤ i ∧ i < m) ∨ (1 ≤ j ∧ j < m) ∨ (1 ≤ k ∧ k < m) → f i j k = 0) :
    ∑ pk ∈ antidiagonal m, ∑ ij ∈ antidiagonal pk.1, f ij.1 ij.2 pk.2 =
      f m 0 0 + f 0 m 0 + f 0 0 m := by
  rw [sum_antidiagonal_two_of_vanish hm (fun p k ↦ ∑ ij ∈ antidiagonal p, f ij.1 ij.2 k)]
  · have h0 : ∑ ij ∈ antidiagonal 0, f ij.1 ij.2 m = f 0 0 m := by simp
    rw [h0, sum_antidiagonal_two_of_vanish hm (fun i j ↦ f i j 0)]
    · abel
    · exact fun i j _ hi1 him ↦ hvan i j 0 (by omega) (Or.inl ⟨hi1, him⟩)
  · intro p k _ hp1 hpm; refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have := mem_antidiagonal.mp hij
    exact hvan ij.1 ij.2 k (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- If `hDef : IsFormalDeformation N μ Nt` vanishes in all degrees `1 ≤ k < m` (`m ≥ 1`), then
`μ m` is a `2`-cocycle in the adjoint Loday–Pirashvili cochain complex (`d2 (μ m) = 0`). -/
theorem IsFormalDeformation.d2_eq_zero_of_vanish_lt (hDef : IsFormalDeformation N μ Nt)
    {m : ℕ} (hm : 1 ≤ m) (hvan : ∀ k, 1 ≤ k → k < m → μ k = 0 ∧ Nt k = 0) :
    (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).toLeibnizBimodule.d2 (μ m) = 0 := by
  ext x y z; have heq := hDef.leibniz m x y z
  rw [sum_antidiagonal_two_of_vanish hm (fun i j ↦ μ i x (μ j y z))
      (fun i _ _ h1 h2 ↦ by rw [(hvan i h1 h2).1]; simp),
    sum_antidiagonal_two_of_vanish hm (fun i j ↦ μ i (μ j x y) z)
      (fun i _ _ h1 h2 ↦ by rw [(hvan i h1 h2).1]; simp),
    sum_antidiagonal_two_of_vanish hm (fun i j ↦ μ i y (μ j x z))
      (fun i _ _ h1 h2 ↦ by rw [(hvan i h1 h2).1]; simp)] at heq
  simp only [hDef.zero_bracket, LeftLeibnizAlgebra.bracketBil_apply] at heq
  rw [LeibnizBimodule.d2_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    NijenhuisLeibnizBimodule.adjoint_toLeibnizBimodule, LeibnizBimodule.adjoint_lact_apply,
    LeibnizBimodule.adjoint_lact_apply, LeibnizBimodule.adjoint_ract_apply]
  have hsub := sub_eq_zero.mpr heq; abel_nf at hsub ⊢; exact hsub

/-- If `hDef : IsFormalDeformation N μ Nt` vanishes in all degrees `1 ≤ k < m` (`m ≥ 1`), then
`-curriedOpD1 (Nt m) - curriedPhi2 (μ m) = 0` in the adjoint Nijenhuis Leibniz bimodule. -/
theorem IsFormalDeformation.op_cocycle_eq_zero_of_vanish_lt (hDef : IsFormalDeformation N μ Nt)
    {m : ℕ} (hm : 1 ≤ m) (hvan : ∀ k, 1 ≤ k → k < m → μ k = 0 ∧ Nt k = 0) :
    -(NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).curriedOpD1 (Nt m) -
      (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).curriedPhi2 (μ m) = 0 := by
  ext u v; have heq := hDef.nijenhuis m u v
  rw [sum_antidiagonal_three_of_vanish hm (fun i j k ↦ μ i (Nt j u) (Nt k v))
      (by rintro i j k _ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            simp [(hvan _ h1 h2).1, (hvan _ h1 h2).2]),
    sum_antidiagonal_three_of_vanish hm (fun i j k ↦ Nt i (μ j (Nt k u) v))
      (by rintro i j k _ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            simp [(hvan _ h1 h2).1, (hvan _ h1 h2).2]),
    sum_antidiagonal_three_of_vanish hm (fun i j k ↦ Nt i (μ j u (Nt k v)))
      (by rintro i j k _ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            simp [(hvan _ h1 h2).1, (hvan _ h1 h2).2]),
    sum_antidiagonal_three_of_vanish hm (fun i j k ↦ Nt i (Nt j (μ k u v)))
      (by rintro i j k _ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            simp [(hvan _ h1 h2).1, (hvan _ h1 h2).2])] at heq
  simp only [hDef.zero_bracket, hDef.zero_op, LeftLeibnizAlgebra.bracketBil_apply] at heq
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.zero_apply,
    NijenhuisLeibnizBimodule.curriedOpD1_apply, NijenhuisLeibnizBimodule.curriedPhi2_apply,
    NijenhuisLeibnizBimodule.adjoint_lact_apply, NijenhuisLeibnizBimodule.adjoint_ract_apply,
    NijenhuisLeibnizBimodule.adjoint_op, nijenhuisBracket_apply, map_add, map_sub]
  have hsub := sub_eq_zero.mpr heq.symm; abel_nf at hsub ⊢; exact hsub

/-- Order-`m` cocycle lemma: if `hDef : IsFormalDeformation N μ Nt` vanishes in all degrees
`1 ≤ k < m` (`m ≥ 1`), then `nlaD2 (μ m, Nt m) = 0` in the adjoint representation. -/
theorem IsFormalDeformation.nlaD2_eq_zero_of_vanish_lt (hDef : IsFormalDeformation N μ Nt)
    {m : ℕ} (hm : 1 ≤ m) (hvan : ∀ k, 1 ≤ k → k < m → μ k = 0 ∧ Nt k = 0) :
    (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).nlaD2 (μ m, Nt m) = 0 := by
  rw [NijenhuisLeibnizBimodule.nlaD2_apply, hDef.d2_eq_zero_of_vanish_lt hm hvan,
    hDef.op_cocycle_eq_zero_of_vanish_lt hm hvan]; rfl

/-- The linear bracket term `μ 1` of a formal deformation satisfies `d2 (μ 1) = 0`. -/
theorem IsFormalDeformation.d2_infinitesimal_bracket_eq_zero (hDef : IsFormalDeformation N μ Nt) :
    (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).toLeibnizBimodule.d2 (μ 1) = 0 :=
  hDef.d2_eq_zero_of_vanish_lt le_rfl (fun _ _ h ↦ by omega)

/-- The infinitesimal pair `(μ 1, Nt 1)` satisfies `-curriedOpD1 (Nt 1) - curriedPhi2 (μ 1) = 0`. -/
theorem IsFormalDeformation.infinitesimal_op_cocycle_eq_zero (hDef : IsFormalDeformation N μ Nt) :
    -(NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).curriedOpD1 (Nt 1) -
      (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).curriedPhi2 (μ 1) = 0 :=
  hDef.op_cocycle_eq_zero_of_vanish_lt le_rfl (fun _ _ h ↦ by omega)

/-- The infinitesimal `(μ 1, Nt 1)` satisfies `nlaD2 (μ 1, Nt 1) = 0` in the adjoint bimodule. -/
theorem IsFormalDeformation.nlaD2_infinitesimal_eq_zero (hDef : IsFormalDeformation N μ Nt) :
    (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).nlaD2 (μ 1, Nt 1) = 0 :=
  hDef.nlaD2_eq_zero_of_vanish_lt le_rfl (fun _ _ h ↦ by omega)

/-- Under `nlaCochainTwoEquiv`, the infinitesimal `(μ 1, Nt 1)` belongs to `nlaCocycles` in degree
`2` of the adjoint Nijenhuis Leibniz cochain complex. -/
theorem IsFormalDeformation.infinitesimal_mem_nlaCocycles (hDef : IsFormalDeformation N μ Nt) :
    (NijenhuisLeibnizBimodule.nlaCochainTwoEquiv R L L).symm (μ 1, Nt 1) ∈
      (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).nlaCocycles
        hDef.isNijenhuisOp_base 2 := by
  rw [NijenhuisLeibnizBimodule.mem_nlaCocycles_iff]
  apply (NijenhuisLeibnizBimodule.nlaCochainThreeEquiv R L L).injective
  rw [NijenhuisLeibnizBimodule.nlaCochainThreeEquiv_nlaCoboundary_two,
    LinearEquiv.apply_symm_apply, hDef.nlaD2_infinitesimal_eq_zero, map_zero]

/-- Degree-`2` Nijenhuis Leibniz cohomology class of the infinitesimal `(μ 1, Nt 1)`. -/
def IsFormalDeformation.infinitesimalClass (hDef : IsFormalDeformation N μ Nt) :
    (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).nlaCohomology
      hDef.isNijenhuisOp_base 2 :=
  (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).mkNlaCohomology2
    hDef.isNijenhuisOp_base (μ 1) (Nt 1) hDef.nlaD2_infinitesimal_eq_zero

end InfinitesimalCocycle

/-! ### Formal isomorphisms, Cauchy inverse series, and equivalence of deformations -/

section FormalIsomorphisms

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Cauchy-convolution product of two power series of `R`-linear maps. -/
def compSeries (α β : ℕ → (L →ₗ[R] L)) (n : ℕ) : L →ₗ[R] L :=
  ∑ ij ∈ antidiagonal n, (α ij.1).comp (β ij.2)

theorem compSeries_def (α β : ℕ → (L →ₗ[R] L)) (n : ℕ) :
    compSeries α β n = ∑ ij ∈ antidiagonal n, (α ij.1).comp (β ij.2) := rfl

@[simp] theorem compSeries_apply (α β : ℕ → (L →ₗ[R] L)) (n : ℕ) (x : L) :
    compSeries α β n x = ∑ ij ∈ antidiagonal n, α ij.1 (β ij.2 x) := LinearMap.sum_apply _ _ _

private lemma seriesLinearMap_injective :
    Function.Injective (FormalSeriesModule.seriesLinearMap (R := R) (M := L) (N := L)) := by
  intro α β h; funext n; ext m
  simpa only [FormalSeriesModule.coeff_seriesLinearMap_inl] using
    congrArg (fun f ↦ (f (FormalSeriesModule.inl m)).coeff n) h

private lemma seriesLinearMap_trivialOpSeries_id :
    FormalSeriesModule.seriesLinearMap (trivialOpSeries (LinearMap.id : L →ₗ[R] L)) =
      LinearMap.id := by
  ext x n; rw [FormalSeriesModule.coeff_seriesLinearMap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; cases k with | zero => exact (hk0 rfl).elim | succ _ => simp
  · simp

/-- `FormalSeriesModule.seriesLinearMap` sends `compSeries α β` to composition of `R⟦X⟧`-linear
maps. -/
theorem seriesLinearMap_compSeries (α β : ℕ → (L →ₗ[R] L)) :
    FormalSeriesModule.seriesLinearMap (compSeries α β) =
      (FormalSeriesModule.seriesLinearMap α).comp (FormalSeriesModule.seriesLinearMap β) := by
  ext x n; simp only [LinearMap.comp_apply, FormalSeriesModule.coeff_seriesLinearMap,
    compSeries_apply, map_sum]
  exact (sum_antidiagonal_snd_eq_fst n fun i j k ↦ α i (β j (x.coeff k))).symm

/-- Cauchy-convolution inverse series `ψ⁻¹` of `ψ : ℕ → (L →ₗ[R] L)` normalized at `0 ↦ id`. -/
def invSeries (ψ : ℕ → (L →ₗ[R] L)) : ℕ → (L →ₗ[R] L)
  | 0 => LinearMap.id
  | n + 1 => -∑ k : Fin (n + 1), (invSeries ψ k.1).comp (ψ (n + 1 - k.1))
termination_by n => n

@[simp] theorem invSeries_zero (ψ : ℕ → (L →ₗ[R] L)) : invSeries ψ 0 = LinearMap.id := by
  rw [invSeries]

/-- Recursive Cauchy-convolution formula for `invSeries ψ (n + 1)`. -/
theorem invSeries_succ (ψ : ℕ → (L →ₗ[R] L)) (n : ℕ) :
    invSeries ψ (n + 1) = -∑ k : Fin (n + 1), (invSeries ψ k.1).comp (ψ (n + 1 - k.1)) := by
  rw [invSeries]

/-- Left Cauchy-inverse law `compSeries (invSeries ψ) ψ = trivialOpSeries LinearMap.id`. -/
theorem compSeries_invSeries_left {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id) :
    compSeries (invSeries ψ) ψ = trivialOpSeries LinearMap.id := by
  funext n; cases n with
  | zero => simp [compSeries_def, hψ]
  | succ n =>
    rw [compSeries_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.sub_self, hψ, LinearMap.comp_id,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ (invSeries ψ k).comp (ψ (n + 1 - k))),
      invSeries_succ, add_neg_cancel, trivialOpSeries_succ]

/-- Left-inverse law `(seriesLinearMap (invSeries ψ)).comp (seriesLinearMap ψ) = LinearMap.id`. -/
theorem seriesLinearMap_invSeries_comp {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id) :
    (FormalSeriesModule.seriesLinearMap (invSeries ψ)).comp
        (FormalSeriesModule.seriesLinearMap ψ) = LinearMap.id := by
  rw [← seriesLinearMap_compSeries, compSeries_invSeries_left hψ,
    seriesLinearMap_trivialOpSeries_id]

/-- Right-inverse law `(seriesLinearMap ψ).comp (seriesLinearMap (invSeries ψ)) = LinearMap.id`. -/
theorem seriesLinearMap_comp_invSeries {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id) :
    (FormalSeriesModule.seriesLinearMap ψ).comp
        (FormalSeriesModule.seriesLinearMap (invSeries ψ)) = LinearMap.id := by
  let S := FormalSeriesModule.seriesLinearMap ψ
  let S' := FormalSeriesModule.seriesLinearMap (invSeries ψ)
  let S'' := FormalSeriesModule.seriesLinearMap (invSeries (invSeries ψ))
  have h1 := seriesLinearMap_invSeries_comp hψ
  have h2 := seriesLinearMap_invSeries_comp (invSeries_zero ψ)
  calc S.comp S' = (S''.comp S').comp (S.comp S') := by rw [h2, LinearMap.id_comp]
    _ = S''.comp ((S'.comp S).comp S') := by rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = LinearMap.id := by rw [h1, LinearMap.id_comp, h2]

/-- Right Cauchy-inverse law `compSeries ψ (invSeries ψ) = trivialOpSeries LinearMap.id`. -/
theorem compSeries_invSeries_right {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id) :
    compSeries ψ (invSeries ψ) = trivialOpSeries LinearMap.id :=
  seriesLinearMap_injective <| by
    rw [seriesLinearMap_compSeries, seriesLinearMap_comp_invSeries hψ,
      seriesLinearMap_trivialOpSeries_id]

/-- Bundled `R⟦X⟧`-linear automorphism of `FormalSeriesModule R L` induced by `ψ` (`ψ 0 = id`). -/
noncomputable def seriesLinearEquiv {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id) :
    FormalSeriesModule R L ≃ₗ[R⟦X⟧] FormalSeriesModule R L where
  toLinearMap := FormalSeriesModule.seriesLinearMap ψ
  invFun := FormalSeriesModule.seriesLinearMap (invSeries ψ)
  left_inv x := LinearMap.congr_fun (seriesLinearMap_invSeries_comp hψ) x
  right_inv x := LinearMap.congr_fun (seriesLinearMap_comp_invSeries hψ) x

@[simp] theorem seriesLinearEquiv_apply {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id)
    (x : FormalSeriesModule R L) :
    seriesLinearEquiv hψ x = FormalSeriesModule.seriesLinearMap ψ x := rfl
@[simp] theorem seriesLinearEquiv_symm_apply {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id)
    (x : FormalSeriesModule R L) :
    (seriesLinearEquiv hψ).symm x = FormalSeriesModule.seriesLinearMap (invSeries ψ) x := rfl

/-- A formal isomorphism `ψ` from `(μ, Nt)` to `(μ', Nt')` is a power series `ψ : ℕ → (L →ₗ[R] L)`
with `ψ 0 = LinearMap.id` satisfying the Cauchy-product bracket and operator intertwining
identities in every degree `n : ℕ`. -/
structure IsFormalIsomorphism (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L))
    (μ' : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt' : ℕ → (L →ₗ[R] L))
    (ψ : ℕ → (L →ₗ[R] L)) : Prop where
  /-- Degree-zero map equals `LinearMap.id`. -/
  zero_eq : ψ 0 = LinearMap.id
  /-- Cauchy-product bracket intertwining in every degree `n`. -/
  map_bracket : ∀ (n : ℕ) (x y : L),
    ∑ ij ∈ antidiagonal n, ψ ij.1 (μ' ij.2 x y) =
      ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, μ ij.1 (ψ ij.2 x) (ψ pk.2 y)
  /-- Cauchy-product operator intertwining in every degree `n`. -/
  map_op : ∀ n : ℕ,
    ∑ ij ∈ antidiagonal n, (ψ ij.1).comp (Nt' ij.2) = ∑ ij ∈ antidiagonal n, (Nt ij.1).comp (ψ ij.2)

/-- Unfolding characterization of `IsFormalIsomorphism`. -/
@[simp, grind =] theorem isFormalIsomorphism_iff
    (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L))
    (μ' : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt' : ℕ → (L →ₗ[R] L)) (ψ : ℕ → (L →ₗ[R] L)) :
    IsFormalIsomorphism μ Nt μ' Nt' ψ ↔
      ψ 0 = LinearMap.id ∧
        (∀ (n : ℕ) (x y : L),
          ∑ ij ∈ antidiagonal n, ψ ij.1 (μ' ij.2 x y) =
            ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, μ ij.1 (ψ ij.2 x) (ψ pk.2 y)) ∧
        (∀ n : ℕ, ∑ ij ∈ antidiagonal n, (ψ ij.1).comp (Nt' ij.2) =
            ∑ ij ∈ antidiagonal n, (Nt ij.1).comp (ψ ij.2)) :=
  ⟨fun h ↦ ⟨h.zero_eq, h.map_bracket, h.map_op⟩, fun ⟨hz, hb, ho⟩ ↦ ⟨hz, hb, ho⟩⟩

variable {μ μ' : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt Nt' ψ : ℕ → (L →ₗ[R] L)}

/-- Pointwise form of the operator intertwining identity of `IsFormalIsomorphism`. -/
theorem IsFormalIsomorphism.map_op_apply (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ)
    (n : ℕ) (x : L) :
    ∑ ij ∈ antidiagonal n, ψ ij.1 (Nt' ij.2 x) = ∑ ij ∈ antidiagonal n, Nt ij.1 (ψ ij.2 x) := by
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using LinearMap.congr_fun (hIso.map_op n) x

/-- `IsFormalIsomorphism μ Nt μ' Nt' ψ` is equivalent to `ψ 0 = LinearMap.id` together with
`FormalSeriesModule.seriesLinearMap ψ` intertwining `formalBracket μ'` with `formalBracket μ` and
`seriesLinearMap Nt'` with `seriesLinearMap Nt`. -/
theorem isFormalIsomorphism_iff_formalSeriesModule
    (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L))
    (μ' : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt' : ℕ → (L →ₗ[R] L)) (ψ : ℕ → (L →ₗ[R] L)) :
    IsFormalIsomorphism μ Nt μ' Nt' ψ ↔
      ψ 0 = LinearMap.id ∧
        (∀ x y : FormalSeriesModule R L,
          FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.formalBracket μ' x y) =
            FormalSeriesModule.formalBracket μ
              (FormalSeriesModule.seriesLinearMap ψ x)
              (FormalSeriesModule.seriesLinearMap ψ y)) ∧
        (∀ x : FormalSeriesModule R L,
          FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.seriesLinearMap Nt' x) =
            FormalSeriesModule.seriesLinearMap Nt (FormalSeriesModule.seriesLinearMap ψ x)) := by
  set S := FormalSeriesModule.seriesLinearMap ψ
  set B := FormalSeriesModule.formalBracket μ; set B' := FormalSeriesModule.formalBracket μ'
  set T := FormalSeriesModule.seriesLinearMap Nt; set T' := FormalSeriesModule.seriesLinearMap Nt'
  have hB_lhs (u v : L) (n : ℕ) :
      (S (B' (FormalSeriesModule.inl u) (FormalSeriesModule.inl v))).coeff n =
        ∑ ij ∈ antidiagonal n, ψ ij.1 (μ' ij.2 u v) := by
    rw [FormalSeriesModule.coeff_seriesLinearMap]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_formalBracket_inl]
  have hB_rhs (u v : L) (n : ℕ) :
      (B (S (FormalSeriesModule.inl u)) (S (FormalSeriesModule.inl v))).coeff n =
        ∑ pk ∈ antidiagonal n, ∑ ij ∈ antidiagonal pk.1, μ ij.1 (ψ ij.2 u) (ψ pk.2 v) := by
    rw [FormalSeriesModule.coeff_formalBracket]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [FormalSeriesModule.coeff_seriesLinearMap_inl,
        FormalSeriesModule.coeff_seriesLinearMap_inl]
  have hO_lhs (u : L) (n : ℕ) :
      (S (T' (FormalSeriesModule.inl u))).coeff n =
        ∑ ij ∈ antidiagonal n, ψ ij.1 (Nt' ij.2 u) := by
    rw [FormalSeriesModule.coeff_seriesLinearMap]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_seriesLinearMap_inl]
  have hO_rhs (u : L) (n : ℕ) :
      (T (S (FormalSeriesModule.inl u))).coeff n =
        ∑ ij ∈ antidiagonal n, Nt ij.1 (ψ ij.2 u) := by
    rw [FormalSeriesModule.coeff_seriesLinearMap]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [FormalSeriesModule.coeff_seriesLinearMap_inl]
  constructor
  · intro hIso; refine ⟨hIso.zero_eq, fun x y ↦ ?_, fun x ↦ ?_⟩
    · let F : FormalSeriesModule R L →ₗ[R⟦X⟧]
          FormalSeriesModule R L →ₗ[R⟦X⟧] FormalSeriesModule R L :=
        LinearMap.mk₂ R⟦X⟧ (fun a b ↦ S (B' a b) - B (S a) (S b))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
          (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
          (fun _ _ _ ↦ by simp only [map_add]; abel)
          (fun _ _ _ ↦ by simp only [map_smul, smul_sub])
      refine sub_eq_zero.mp (eq_zero_of_inl_two (F := F) (fun u v ↦ ?_) (fun n a b ↦ ?_) x y)
      · refine FormalSeriesModule.ext fun n ↦ ?_
        simp only [F, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub, hB_lhs, hB_rhs,
          hIso.map_bracket n u v, sub_self, FormalSeriesModule.coeff_zero]
      · simp only [F, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub]
        rw [coeff_seriesLinearMap_congr_of_le ψ le_rfl fun _ hk ↦
            FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
              (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) a).symm)
              (fun _ hj ↦ (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) b).symm),
          FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
            (fun _ hk ↦ coeff_seriesLinearMap_congr_of_le ψ le_rfl fun _ hj ↦
              (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) a).symm)
            (fun _ hk ↦ coeff_seriesLinearMap_congr_of_le ψ le_rfl fun _ hj ↦
              (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) b).symm)]
    · let G : FormalSeriesModule R L →ₗ[R⟦X⟧] FormalSeriesModule R L := S.comp T' - T.comp S
      refine sub_eq_zero.mp (eq_zero_of_inl_one (F := G) (fun u ↦ ?_) (fun n a ↦ ?_) x)
      · refine FormalSeriesModule.ext fun n ↦ ?_
        simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, FormalSeriesModule.coeff_sub,
          hO_lhs, hO_rhs, hIso.map_op_apply n u, sub_self, FormalSeriesModule.coeff_zero]
      · simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, FormalSeriesModule.coeff_sub]
        rw [coeff_seriesLinearMap_congr_of_le ψ le_rfl fun _ hk ↦
            coeff_seriesLinearMap_congr_of_le Nt' le_rfl fun _ hj ↦
              (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) a).symm,
          coeff_seriesLinearMap_congr_of_le Nt le_rfl fun _ hk ↦
            coeff_seriesLinearMap_congr_of_le ψ le_rfl fun _ hj ↦
              (FormalSeriesModule.coeff_trunc_of_le (hj.trans hk) a).symm]
  · rintro ⟨hz, hB, hO⟩; refine ⟨hz, fun n x y ↦ ?_, fun n ↦ LinearMap.ext fun x ↦ ?_⟩
    · simpa only [hB_lhs, hB_rhs] using
        congrArg (fun s ↦ s.coeff n) (hB (FormalSeriesModule.inl x) (FormalSeriesModule.inl y))
    · simpa only [LinearMap.sum_apply, LinearMap.comp_apply, hO_lhs, hO_rhs] using
        congrArg (fun s ↦ s.coeff n) (hO (FormalSeriesModule.inl x))

/-- Bundled `R⟦X⟧`-Nijenhuis left Leibniz algebra equivalence from `FormalDeformationAlgebra hDef'`
to `FormalDeformationAlgebra hDef` induced by `hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ`. -/
noncomputable def IsFormalIsomorphism.toNijenhuisLeibnizEquiv {N : L →ₗ[R] L}
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) :
    NijenhuisLeibnizEquiv R⟦X⟧ (FormalDeformationAlgebra hDef') (FormalDeformationAlgebra hDef)
      (FormalDeformationAlgebra.deformedSeriesOp hDef')
      (FormalDeformationAlgebra.deformedSeriesOp hDef) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨FormalSeriesModule.seriesLinearMap ψ x.val⟩
      map_add' := fun x y ↦
        FormalDeformationAlgebra.ext ((FormalSeriesModule.seriesLinearMap ψ).map_add x.val y.val)
      map_smul' := fun r x ↦
        FormalDeformationAlgebra.ext ((FormalSeriesModule.seriesLinearMap ψ).map_smul r x.val)
      invFun := fun y ↦ ⟨FormalSeriesModule.seriesLinearMap (invSeries ψ) y.val⟩
      left_inv := fun x ↦ FormalDeformationAlgebra.ext <|
        (seriesLinearEquiv hIso.zero_eq).symm_apply_apply x.val
      right_inv := fun y ↦ FormalDeformationAlgebra.ext <|
        (seriesLinearEquiv hIso.zero_eq).apply_symm_apply y.val }
  map_lie' x y := FormalDeformationAlgebra.ext <|
    ((isFormalIsomorphism_iff_formalSeriesModule μ Nt μ' Nt' ψ).mp hIso).2.1 x.val y.val
  map_op' x := FormalDeformationAlgebra.ext <|
    (((isFormalIsomorphism_iff_formalSeriesModule μ Nt μ' Nt' ψ).mp hIso).2.2 x.val).symm

@[simp] theorem IsFormalIsomorphism.toNijenhuisLeibnizEquiv_val {N : L →ₗ[R] L}
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) (x : FormalDeformationAlgebra hDef') :
    (hIso.toNijenhuisLeibnizEquiv hDef hDef' x).val =
      FormalSeriesModule.seriesLinearMap ψ x.val := rfl

/-- The constant identity series `trivialOpSeries LinearMap.id` is a formal isomorphism. -/
theorem isFormalIsomorphism_id (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L)) :
    IsFormalIsomorphism μ Nt μ Nt (trivialOpSeries LinearMap.id) := by
  rw [isFormalIsomorphism_iff_formalSeriesModule]
  refine ⟨rfl, fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [seriesLinearMap_trivialOpSeries_id]

/-- Cauchy-inverse formal isomorphism `invSeries ψ` from `(μ', Nt')` to `(μ, Nt)`. -/
theorem IsFormalIsomorphism.inv (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) :
    IsFormalIsomorphism μ' Nt' μ Nt (invSeries ψ) := by
  obtain ⟨h0, hB, hO⟩ := (isFormalIsomorphism_iff_formalSeriesModule μ Nt μ' Nt' ψ).mp hIso
  rw [isFormalIsomorphism_iff_formalSeriesModule]
  let e := seriesLinearEquiv h0
  have hr : ∀ s, FormalSeriesModule.seriesLinearMap ψ
      (FormalSeriesModule.seriesLinearMap (invSeries ψ) s) = s := e.apply_symm_apply
  refine ⟨invSeries_zero ψ, fun x y ↦ e.injective ?_, fun x ↦ e.injective ?_⟩
  · change FormalSeriesModule.seriesLinearMap ψ _ = FormalSeriesModule.seriesLinearMap ψ _
    rw [hr, hB, hr, hr]
  · change FormalSeriesModule.seriesLinearMap ψ _ = FormalSeriesModule.seriesLinearMap ψ _
    rw [hr, hO, hr]

/-- Composition `compSeries ψ₁ ψ₂` of formal isomorphisms. -/
theorem IsFormalIsomorphism.comp {μ₁ μ₂ μ₃ : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    {Nt₁ Nt₂ Nt₃ ψ₁ ψ₂ : ℕ → (L →ₗ[R] L)}
    (h₁ : IsFormalIsomorphism μ₁ Nt₁ μ₂ Nt₂ ψ₁)
    (h₂ : IsFormalIsomorphism μ₂ Nt₂ μ₃ Nt₃ ψ₂) :
    IsFormalIsomorphism μ₁ Nt₁ μ₃ Nt₃ (compSeries ψ₁ ψ₂) := by
  obtain ⟨hz₁, hB₁, hO₁⟩ := (isFormalIsomorphism_iff_formalSeriesModule μ₁ Nt₁ μ₂ Nt₂ ψ₁).mp h₁
  obtain ⟨hz₂, hB₂, hO₂⟩ := (isFormalIsomorphism_iff_formalSeriesModule μ₂ Nt₂ μ₃ Nt₃ ψ₂).mp h₂
  rw [isFormalIsomorphism_iff_formalSeriesModule]
  refine ⟨by simp [compSeries_def, hz₁, hz₂], fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [seriesLinearMap_compSeries, LinearMap.comp_apply, hB₂, hB₁]
  · simp only [seriesLinearMap_compSeries, LinearMap.comp_apply, hO₂, hO₁]

/-- Equivalence of formal one-parameter deformations via the existence of a formal isomorphism. -/
def FormalDeformationEquiv (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L))
    (μ' : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt' : ℕ → (L →ₗ[R] L)) : Prop :=
  ∃ ψ : ℕ → (L →ₗ[R] L), IsFormalIsomorphism μ Nt μ' Nt' ψ

/-- Reflexivity of `FormalDeformationEquiv`. -/
theorem FormalDeformationEquiv.refl (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L)) :
    FormalDeformationEquiv μ Nt μ Nt := ⟨trivialOpSeries LinearMap.id, isFormalIsomorphism_id μ Nt⟩

/-- Symmetry of `FormalDeformationEquiv`. -/
theorem FormalDeformationEquiv.symm (h : FormalDeformationEquiv μ Nt μ' Nt') :
    FormalDeformationEquiv μ' Nt' μ Nt := let ⟨ψ, hψ⟩ := h; ⟨invSeries ψ, hψ.inv⟩

/-- Transitivity of `FormalDeformationEquiv`. -/
theorem FormalDeformationEquiv.trans {μ₁ μ₂ μ₃ : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    {Nt₁ Nt₂ Nt₃ : ℕ → (L →ₗ[R] L)}
    (h₁ : FormalDeformationEquiv μ₁ Nt₁ μ₂ Nt₂) (h₂ : FormalDeformationEquiv μ₂ Nt₂ μ₃ Nt₃) :
    FormalDeformationEquiv μ₁ Nt₁ μ₃ Nt₃ :=
  let ⟨ψ₁, hψ₁⟩ := h₁; let ⟨ψ₂, hψ₂⟩ := h₂; ⟨compSeries ψ₁ ψ₂, hψ₁.comp hψ₂⟩

/-- `FormalDeformationEquiv` is an equivalence relation on formal deformation pairs `(μ, Nt)`. -/
theorem equivalence_formalDeformationEquiv :
    Equivalence (fun p q : (ℕ → (L →ₗ[R] L →ₗ[R] L)) × (ℕ → (L →ₗ[R] L)) ↦
      FormalDeformationEquiv p.1 p.2 q.1 q.2) :=
  ⟨fun p ↦ FormalDeformationEquiv.refl p.1 p.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Transport of `IsFormalDeformation` along any `IsFormalIsomorphism`. -/
theorem IsFormalDeformation.of_isFormalIsomorphism {N : L →ₗ[R] L}
    (hDef : IsFormalDeformation N μ Nt) (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) :
    IsFormalDeformation N μ' Nt' := by
  obtain ⟨hb, ho, hleib, hnij⟩ := (isFormalDeformation_iff_formalSeriesModule N μ Nt).mp hDef
  obtain ⟨hz, hB, hO⟩ := (isFormalIsomorphism_iff_formalSeriesModule μ Nt μ' Nt' ψ).mp hIso
  rw [isFormalDeformation_iff_formalSeriesModule]; let e := seriesLinearEquiv hz
  refine ⟨?_, ?_, fun x y z ↦ e.injective ?_, fun x y ↦ e.injective ?_⟩
  · ext x y
    simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
      Nat.sub_zero, hz, LinearMap.id_apply, hb] using hIso.map_bracket 0 x y
  · simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
      Nat.sub_zero, hz, LinearMap.id_comp, LinearMap.comp_id, ho] using hIso.map_op 0
  · change FormalSeriesModule.seriesLinearMap ψ _ = FormalSeriesModule.seriesLinearMap ψ _
    simp only [map_add, hB]; exact hleib _ _ _
  · change FormalSeriesModule.seriesLinearMap ψ _ = FormalSeriesModule.seriesLinearMap ψ _
    simp only [hB, hO, map_sub, map_add]
    simpa only [map_sub, map_add] using
      hnij (FormalSeriesModule.seriesLinearMap ψ x) (FormalSeriesModule.seriesLinearMap ψ y)

/-- Conjugate formal bracket series `(ψ⁻¹ ∘ μ_t ∘ (ψ × ψ))_n` induced by `ψ : ℕ → (L →ₗ[R] L)`. -/
noncomputable def conjBracket (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (ψ : ℕ → (L →ₗ[R] L))
    (n : ℕ) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R
    (fun x y ↦
      (FormalSeriesModule.seriesLinearMap (invSeries ψ)
        (FormalSeriesModule.formalBracket μ
          (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl x))
          (FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.inl y)))).coeff n)
    (fun _ _ _ ↦ by simp)
    (fun c x _ ↦ by
      rw [inl_smul_eq_C_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul,
        ← PowerSeries.algebraMap_eq, IsScalarTower.algebraMap_smul,
        FormalSeriesModule.coeff_smul_base])
    (fun _ _ _ ↦ by simp)
    (fun c _ y ↦ by
      rw [inl_smul_eq_C_smul, map_smul, map_smul, map_smul, ← PowerSeries.algebraMap_eq,
        IsScalarTower.algebraMap_smul, FormalSeriesModule.coeff_smul_base])

/-- Conjugate formal operator series `ψ⁻¹ ∘ N_t ∘ ψ` induced by `ψ : ℕ → (L →ₗ[R] L)`. -/
def conjOp (Nt ψ : ℕ → (L →ₗ[R] L)) : ℕ → (L →ₗ[R] L) :=
  compSeries (invSeries ψ) (compSeries Nt ψ)

/-- For any `ψ` with `ψ 0 = LinearMap.id`, `ψ` is a formal isomorphism from `(μ, Nt)` to
`(conjBracket μ ψ, conjOp Nt ψ)`. -/
theorem isFormalIsomorphism_conj (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L))
    {ψ : ℕ → (L →ₗ[R] L)} (hψ : ψ 0 = LinearMap.id) :
    IsFormalIsomorphism μ Nt (conjBracket μ ψ) (conjOp Nt ψ) ψ := by
  rw [isFormalIsomorphism_iff_formalSeriesModule]
  set S := FormalSeriesModule.seriesLinearMap ψ
  set S' := FormalSeriesModule.seriesLinearMap (invSeries ψ)
  set B := FormalSeriesModule.formalBracket μ
  have hSS' : ∀ s, S (S' s) = s := (seriesLinearEquiv hψ).apply_symm_apply
  refine ⟨hψ, fun x y ↦ ?_, fun x ↦ ?_⟩
  · have heq : FormalSeriesModule.formalBracket (conjBracket μ ψ) x y = S' (B (S x) (S y)) := by
      let F : FormalSeriesModule R L →ₗ[R⟦X⟧]
          FormalSeriesModule R L →ₗ[R⟦X⟧] FormalSeriesModule R L :=
        LinearMap.mk₂ R⟦X⟧
          (fun a b ↦ FormalSeriesModule.formalBracket (conjBracket μ ψ) a b - S' (B (S a) (S b)))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
          (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
          (fun _ _ _ ↦ by simp only [map_add]; abel)
          (fun _ _ _ ↦ by simp only [map_smul, smul_sub])
      refine sub_eq_zero.mp (eq_zero_of_inl_two (F := F) (fun u v ↦ ?_) (fun n a b ↦ ?_) x y)
      · refine FormalSeriesModule.ext fun n ↦ ?_
        simp only [F, S, S', B, conjBracket, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub,
          FormalSeriesModule.coeff_formalBracket_inl, sub_self, FormalSeriesModule.coeff_zero]
      · simp only [F, LinearMap.mk₂_apply, FormalSeriesModule.coeff_sub]
        rw [FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
            (fun _ hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk a).symm)
            (fun _ hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk b).symm),
          coeff_seriesLinearMap_congr_of_le (invSeries ψ) le_rfl fun _ hk ↦
            FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
              (fun _ hj ↦ coeff_seriesLinearMap_congr_of_le ψ le_rfl fun _ hi ↦
                (FormalSeriesModule.coeff_trunc_of_le ((hi.trans hj).trans hk) a).symm)
              (fun _ hj ↦ coeff_seriesLinearMap_congr_of_le ψ le_rfl fun _ hi ↦
                (FormalSeriesModule.coeff_trunc_of_le ((hi.trans hj).trans hk) b).symm)]
    rw [heq, hSS']
  · simp only [conjOp, seriesLinearMap_compSeries, LinearMap.comp_apply]; exact hSS' _

/-- Stability of `IsFormalDeformation` under conjugation by `ψ` with `ψ 0 = LinearMap.id`. -/
theorem IsFormalDeformation.conj {N : L →ₗ[R] L} (hDef : IsFormalDeformation N μ Nt)
    (hψ : ψ 0 = LinearMap.id) :
    IsFormalDeformation N (conjBracket μ ψ) (conjOp Nt ψ) :=
  hDef.of_isFormalIsomorphism (isFormalIsomorphism_conj μ Nt hψ)

end FormalIsomorphisms

/-! ### Cohomology invariance of infinitesimals -/

section CohomologyInvariance

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {N : L →ₗ[R] L} {μ μ' : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt Nt' ψ : ℕ → (L →ₗ[R] L)}

/-- Order-`m` bracket coboundary difference under a formal isomorphism vanishing below `m`. -/
theorem IsFormalIsomorphism.bracket_sub_eq_d1_of_vanish_lt
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) {m : ℕ} (hm : 1 ≤ m)
    (hψ : ∀ k, 1 ≤ k → k < m → ψ k = 0)
    (hμ : ∀ k, 1 ≤ k → k < m → μ k = 0 ∧ μ' k = 0) :
    μ' m - μ m =
      (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).toLeibnizBimodule.d1 (ψ m) := by
  ext x y; have heq := hIso.map_bracket m x y
  rw [sum_antidiagonal_two_of_vanish hm (fun i j ↦ ψ i (μ' j x y))
      (fun i _ _ h1 h2 ↦ by rw [hψ i h1 h2]; simp),
    sum_antidiagonal_three_of_vanish hm (fun i j k ↦ μ i (ψ j x) (ψ k y))
      (by rintro i j k _ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [(hμ i h1 h2).1]; simp
          · rw [hψ j h1 h2]; simp
          · rw [hψ k h1 h2]; simp)] at heq
  simp only [hIso.zero_eq, hDef.zero_bracket, hDef'.zero_bracket, LinearMap.id_apply,
    LeftLeibnizAlgebra.bracketBil_apply] at heq
  simp only [LinearMap.sub_apply, LeibnizBimodule.d1_apply,
    NijenhuisLeibnizBimodule.adjoint_toLeibnizBimodule, LeibnizBimodule.adjoint_lact_apply,
    LeibnizBimodule.adjoint_ract_apply]
  apply sub_eq_zero.mp
  have hrel : (μ' m x y - μ m x y) - (⁅x, ψ m y⁆ + ⁅ψ m x, y⁆ - ψ m ⁅x, y⁆) =
      (μ' m x y + ψ m ⁅x, y⁆) - (μ m x y + ⁅ψ m x, y⁆ + ⁅x, ψ m y⁆) := by abel
  rw [hrel, sub_eq_zero.mpr heq]

/-- Order-`m` operator coboundary difference under a formal isomorphism vanishing below `m`. -/
theorem IsFormalIsomorphism.op_sub_eq_neg_curriedPhi1_of_vanish_lt
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) {m : ℕ} (hm : 1 ≤ m)
    (hψ : ∀ k, 1 ≤ k → k < m → ψ k = 0)
    (hN : ∀ k, 1 ≤ k → k < m → Nt k = 0 ∧ Nt' k = 0) :
    Nt' m - Nt m =
      -(NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).curriedPhi1 (ψ m) := by
  ext x; have heq := hIso.map_op_apply m x
  rw [sum_antidiagonal_two_of_vanish hm (fun i j ↦ ψ i (Nt' j x))
      (fun i _ _ h1 h2 ↦ by rw [hψ i h1 h2]; simp),
    sum_antidiagonal_two_of_vanish hm (fun i j ↦ Nt i (ψ j x))
      (fun i _ _ h1 h2 ↦ by rw [(hN i h1 h2).1]; simp)] at heq
  simp only [hIso.zero_eq, hDef.zero_op, hDef'.zero_op, LinearMap.id_apply] at heq
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, NijenhuisLeibnizBimodule.curriedPhi1_apply,
    NijenhuisLeibnizBimodule.adjoint_op]
  apply sub_eq_zero.mp
  have hrel : (Nt' m x - Nt m x) - -(ψ m (N x) - N (ψ m x)) =
      (Nt' m x + ψ m (N x)) - (N (ψ m x) + Nt m x) := by abel
  rw [hrel, sub_eq_zero.mpr heq]

/-- Under a formal isomorphism `ψ`, the infinitesimal brackets satisfy `μ' 1 - μ 1 = d1 (ψ 1)`. -/
theorem IsFormalIsomorphism.infinitesimal_bracket_sub_eq_d1
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) :
    μ' 1 - μ 1 =
      (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).toLeibnizBimodule.d1 (ψ 1) :=
  hIso.bracket_sub_eq_d1_of_vanish_lt hDef hDef' le_rfl (fun _ _ h ↦ by omega)
    (fun _ _ h ↦ by omega)

/-- Under a formal isomorphism `ψ`, the infinitesimal operators satisfy
`Nt' 1 - Nt 1 = -curriedPhi1 (ψ 1)`. -/
theorem IsFormalIsomorphism.infinitesimal_op_sub_eq_neg_curriedPhi1
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) :
    Nt' 1 - Nt 1 =
      -(NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).curriedPhi1 (ψ 1) :=
  hIso.op_sub_eq_neg_curriedPhi1_of_vanish_lt hDef hDef' le_rfl (fun _ _ h ↦ by omega)
    (fun _ _ h ↦ by omega)

/-- Under a formal isomorphism `ψ`, `(μ' 1, Nt' 1) - (μ 1, Nt 1) = nlaD1 (ψ 1, 0)`. -/
theorem IsFormalIsomorphism.infinitesimal_sub_eq_nlaD1
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) :
    (μ' 1, Nt' 1) - (μ 1, Nt 1) =
      (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).nlaD1 (ψ 1, 0) :=
  Prod.ext (hIso.infinitesimal_bracket_sub_eq_d1 hDef hDef') <| by
    simp only [Prod.snd_sub, NijenhuisLeibnizBimodule.nlaD1_apply, map_zero, neg_zero, zero_sub]
    exact hIso.infinitesimal_op_sub_eq_neg_curriedPhi1 hDef hDef'

/-- Two formal deformations connected by a formal isomorphism have equal cohomology classes of
infinitesimals in `H^2_{NLA}(L, L)`. -/
theorem IsFormalIsomorphism.infinitesimalClass_eq
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) :
    hDef.infinitesimalClass = hDef'.infinitesimalClass := by
  change (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).mkNlaCohomology2
      hDef.isNijenhuisOp_base (μ 1) (Nt 1) hDef.nlaD2_infinitesimal_eq_zero =
    (NijenhuisLeibnizBimodule.adjoint hDef.isNijenhuisOp_base).mkNlaCohomology2
      hDef.isNijenhuisOp_base (μ' 1) (Nt' 1) hDef'.nlaD2_infinitesimal_eq_zero
  rw [NijenhuisLeibnizBimodule.mkNlaCohomology2_eq_iff]
  exact ⟨-ψ 1, by rw [map_neg, ← hIso.infinitesimal_bracket_sub_eq_d1 hDef hDef', neg_sub],
    by rw [map_neg, neg_neg, ← neg_sub, hIso.infinitesimal_op_sub_eq_neg_curriedPhi1 hDef hDef',
      neg_neg]⟩

/-- Equivalent formal one-parameter deformations (`FormalDeformationEquiv`) have the same
infinitesimal cohomology class in `H^2_{NLA}(L, L)`. -/
theorem FormalDeformationEquiv.infinitesimalClass_eq
    (hDef : IsFormalDeformation N μ Nt) (hDef' : IsFormalDeformation N μ' Nt')
    (hEq : FormalDeformationEquiv μ Nt μ' Nt') :
    hDef.infinitesimalClass = hDef'.infinitesimalClass :=
  let ⟨_, hIso⟩ := hEq; hIso.infinitesimalClass_eq hDef hDef'

end CohomologyInvariance

/-! ### Cohomological rigidity via Gerstenhaber shears -/

section Rigidity

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A Nijenhuis left Leibniz algebra `(L, N)` is rigid if every formal one-parameter deformation
`(μ, Nt)` of `(L, N)` is formally equivalent to `(trivialBracketSeries R L, trivialOpSeries N)`. -/
def IsRigid {N : L →ₗ[R] L} (_hN : IsNijenhuisOp N) : Prop :=
  ∀ (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L)),
    IsFormalDeformation N μ Nt →
      FormalDeformationEquiv μ Nt (trivialBracketSeries R L) (trivialOpSeries N)

/-- Unfolding characterization of `IsRigid`. -/
@[simp, grind =] theorem isRigid_iff {N : L →ₗ[R] L} (hN : IsNijenhuisOp N) :
    IsRigid hN ↔
      ∀ (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt : ℕ → (L →ₗ[R] L)),
        IsFormalDeformation N μ Nt →
          FormalDeformationEquiv μ Nt (trivialBracketSeries R L) (trivialOpSeries N) := Iff.rfl

/-- Elementary degree-`m` Gerstenhaber shear series `Id - t^m φ`. -/
def shearSeries (m : ℕ) (φ : L →ₗ[R] L) (k : ℕ) : L →ₗ[R] L :=
  if k = 0 then LinearMap.id else if k = m then -φ else 0

@[simp] theorem shearSeries_zero (m : ℕ) (φ : L →ₗ[R] L) : shearSeries m φ 0 = LinearMap.id := rfl

theorem shearSeries_self {m : ℕ} (hm : 1 ≤ m) (φ : L →ₗ[R] L) : shearSeries m φ m = -φ := by
  simp [shearSeries, show m ≠ 0 by omega]

theorem shearSeries_eq_zero {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k ≠ m) (φ : L →ₗ[R] L) :
    shearSeries m φ k = 0 := by simp [shearSeries, show k ≠ 0 by omega, hkm]

private lemma vanish_lt_of_isFormalIsomorphism
    {μ μ' : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt Nt' ψ : ℕ → (L →ₗ[R] L)}
    (hIso : IsFormalIsomorphism μ Nt μ' Nt' ψ) {m : ℕ}
    (hψ : ∀ k, 1 ≤ k → k < m → ψ k = 0)
    (hvan : ∀ k, 1 ≤ k → k < m → μ k = 0 ∧ Nt k = 0) :
    ∀ k, 1 ≤ k → k < m → μ' k = 0 ∧ Nt' k = 0 := by
  intro k hk1 hkm; constructor
  · ext x y; have heq := hIso.map_bracket k x y
    rw [sum_antidiagonal_two_of_vanish hk1 (fun i j ↦ ψ i (μ' j x y))
        (fun i _ _ h1 h2 ↦ by rw [hψ i h1 (h2.trans hkm)]; simp),
      hIso.zero_eq, LinearMap.id_apply, hψ k hk1 hkm, LinearMap.zero_apply, add_zero] at heq
    rw [heq]; refine Finset.sum_eq_zero fun pq hpq ↦ Finset.sum_eq_zero fun ij hij ↦ ?_
    have := mem_antidiagonal.mp hpq; have := mem_antidiagonal.mp hij
    by_cases hj : 1 ≤ ij.2
    · rw [hψ ij.2 hj (by omega)]; simp
    · by_cases hq : 1 ≤ pq.2
      · rw [hψ pq.2 hq (by omega)]; simp
      · rw [show ij.1 = k by omega, (hvan k hk1 hkm).1]; simp
  · ext x; have heq := hIso.map_op_apply k x
    rw [sum_antidiagonal_two_of_vanish hk1 (fun i j ↦ ψ i (Nt' j x))
        (fun i _ _ h1 h2 ↦ by rw [hψ i h1 (h2.trans hkm)]; simp),
      hIso.zero_eq, LinearMap.id_apply, hψ k hk1 hkm, LinearMap.zero_apply, add_zero] at heq
    rw [heq]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have := mem_antidiagonal.mp hij
    by_cases hj : 1 ≤ ij.2
    · rw [hψ ij.2 hj (by omega)]; simp
    · rw [show ij.1 = k by omega, (hvan k hk1 hkm).2]; simp

private structure RigidityState (N : L →ₗ[R] L)
    (μ₀ : ℕ → (L →ₗ[R] L →ₗ[R] L)) (Nt₀ : ℕ → (L →ₗ[R] L)) (s : ℕ) where
  μs : ℕ → (L →ₗ[R] L →ₗ[R] L)
  Ns : ℕ → (L →ₗ[R] L)
  Φs : ℕ → (L →ₗ[R] L)
  hDef : IsFormalDeformation N μs Ns
  hIso : IsFormalIsomorphism μ₀ Nt₀ μs Ns Φs
  hVanish : ∀ k, 1 ≤ k → k ≤ s → μs k = 0 ∧ Ns k = 0

private noncomputable def nextRigidityState {N : L →ₗ[R] L} (hN : IsNijenhuisOp N)
    (hH2 : Subsingleton ((NijenhuisLeibnizBimodule.adjoint hN).nlaCohomology hN 2))
    {μ₀ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt₀ : ℕ → (L →ₗ[R] L)} {s : ℕ}
    (st : RigidityState N μ₀ Nt₀ s) : RigidityState N μ₀ Nt₀ (s + 1) := by
  let m := s + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le s)
  have hlt : ∀ k, 1 ≤ k → k < m → st.μs k = 0 ∧ st.Ns k = 0 :=
    fun k hk1 hkm ↦ st.hVanish k hk1 (Nat.lt_succ_iff.mp hkm)
  have hcoc : (NijenhuisLeibnizBimodule.adjoint hN).nlaD2 (st.μs m, st.Ns m) = 0 :=
    st.hDef.nlaD2_eq_zero_of_vanish_lt hm hlt
  have htriv : (NijenhuisLeibnizBimodule.adjoint hN).mkNlaCohomology2 hN
      (st.μs m) (st.Ns m) hcoc = 0 := Subsingleton.elim _ _
  have hex : ∃ φ : L →ₗ[R] L,
      st.μs m = (NijenhuisLeibnizBimodule.adjoint hN).toLeibnizBimodule.d1 φ ∧
        st.Ns m = -(NijenhuisLeibnizBimodule.adjoint hN).curriedPhi1 φ :=
    ((NijenhuisLeibnizBimodule.adjoint hN).mkNlaCohomology2_eq_zero_iff hN
      (st.μs m) (st.Ns m) hcoc).mp htriv
  let φ := Classical.choose hex; have hφ := Classical.choose_spec hex
  let σ := shearSeries m φ
  have hσ0 : σ 0 = LinearMap.id := shearSeries_zero m φ
  have hσlt : ∀ k, 1 ≤ k → k < m → σ k = 0 :=
    fun k hk1 hkm ↦ shearSeries_eq_zero hk1 (Nat.ne_of_lt hkm) φ
  have hIsoStep := isFormalIsomorphism_conj st.μs st.Ns hσ0
  have hDef' := st.hDef.conj hσ0
  have hvan_lt' := vanish_lt_of_isFormalIsomorphism hIsoStep hσlt hlt
  have hμm : conjBracket st.μs σ m = 0 := by
    have hsub := hIsoStep.bracket_sub_eq_d1_of_vanish_lt st.hDef hDef' hm hσlt
      (fun k hk1 hkm ↦ ⟨(hlt k hk1 hkm).1, (hvan_lt' k hk1 hkm).1⟩)
    rw [show σ m = -φ from shearSeries_self hm φ, map_neg] at hsub
    change conjBracket st.μs σ m - st.μs m =
      -(NijenhuisLeibnizBimodule.adjoint hN).toLeibnizBimodule.d1 φ at hsub
    rw [hφ.1] at hsub; rw [sub_eq_iff_eq_add.mp hsub, neg_add_cancel]
  have hNm : conjOp st.Ns σ m = 0 := by
    have hsub := hIsoStep.op_sub_eq_neg_curriedPhi1_of_vanish_lt st.hDef hDef' hm hσlt
      (fun k hk1 hkm ↦ ⟨(hlt k hk1 hkm).2, (hvan_lt' k hk1 hkm).2⟩)
    rw [show σ m = -φ from shearSeries_self hm φ, map_neg, neg_neg] at hsub
    change conjOp st.Ns σ m - st.Ns m =
      (NijenhuisLeibnizBimodule.adjoint hN).curriedPhi1 φ at hsub
    rw [hφ.2] at hsub; rw [sub_eq_iff_eq_add.mp hsub, add_neg_cancel]
  exact
    { μs := conjBracket st.μs σ, Ns := conjOp st.Ns σ, Φs := compSeries st.Φs σ
      hDef := hDef', hIso := st.hIso.comp hIsoStep
      hVanish := fun k hk1 hks ↦ by
        rcases Nat.lt_or_eq_of_le hks with hlt_m | rfl
        · exact hvan_lt' k hk1 hlt_m
        · exact ⟨hμm, hNm⟩ }

private lemma nextRigidityState_Φs_eq {N : L →ₗ[R] L} (hN : IsNijenhuisOp N)
    (hH2 : Subsingleton ((NijenhuisLeibnizBimodule.adjoint hN).nlaCohomology hN 2))
    {μ₀ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt₀ : ℕ → (L →ₗ[R] L)} {s : ℕ}
    (st : RigidityState N μ₀ Nt₀ s) {k : ℕ} (hk : k ≤ s) :
    (nextRigidityState hN hH2 st).Φs k = st.Φs k := by
  simp only [nextRigidityState, compSeries_def]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single k]
  · rw [Nat.sub_self, shearSeries_zero, LinearMap.comp_id]
  · intro i hi hik; rw [Finset.mem_range_succ_iff] at hi
    rw [shearSeries_eq_zero (by omega) (by omega), LinearMap.comp_zero]
  · intro hk'; exact (hk' (Finset.mem_range_succ_iff.mpr le_rfl)).elim

private noncomputable def rigidityTower {N : L →ₗ[R] L} (hN : IsNijenhuisOp N)
    (hH2 : Subsingleton ((NijenhuisLeibnizBimodule.adjoint hN).nlaCohomology hN 2))
    {μ₀ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt₀ : ℕ → (L →ₗ[R] L)}
    (hDef₀ : IsFormalDeformation N μ₀ Nt₀) : (s : ℕ) → RigidityState N μ₀ Nt₀ s
  | 0 => { μs := μ₀, Ns := Nt₀, Φs := trivialOpSeries LinearMap.id, hDef := hDef₀
           hIso := isFormalIsomorphism_id μ₀ Nt₀, hVanish := fun _ _ hk0 ↦ by omega }
  | s + 1 => nextRigidityState hN hH2 (rigidityTower hN hH2 hDef₀ s)

private lemma rigidityTower_Φs_eq_of_le {N : L →ₗ[R] L} (hN : IsNijenhuisOp N)
    (hH2 : Subsingleton ((NijenhuisLeibnizBimodule.adjoint hN).nlaCohomology hN 2))
    {μ₀ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {Nt₀ : ℕ → (L →ₗ[R] L)}
    (hDef₀ : IsFormalDeformation N μ₀ Nt₀) {k s : ℕ} (hks : k ≤ s) :
    (rigidityTower hN hH2 hDef₀ s).Φs k = (rigidityTower hN hH2 hDef₀ k).Φs k := by
  induction s with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hks; rfl
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hks with rfl | hlt
    · rfl
    · have hks' : k ≤ s := Nat.lt_succ_iff.mp hlt
      rw [rigidityTower, nextRigidityState_Φs_eq hN hH2 _ hks', ih hks']

/-- Cohomological rigidity criterion: if the second adjoint Nijenhuis Leibniz cohomology module
`H^2_{NLA}(L, L)` is trivial (`Subsingleton`), then `(L, N)` is rigid. -/
theorem isRigid_of_subsingleton_nlaCohomology_two {N : L →ₗ[R] L} (hN : IsNijenhuisOp N)
    (hH2 : Subsingleton ((NijenhuisLeibnizBimodule.adjoint hN).nlaCohomology hN 2)) :
    IsRigid hN := by
  intro μ₀ Nt₀ hDef₀
  let T := rigidityTower hN hH2 hDef₀
  let ΦLim : ℕ → (L →ₗ[R] L) := fun k ↦ (T k).Φs k
  refine ⟨ΦLim, ⟨(T 0).hIso.zero_eq, fun n x y ↦ ?_, fun n ↦ ?_⟩⟩
  · have hμ_eq : ∀ r ≤ n, trivialBracketSeries R L r = (T n).μs r := fun r hr ↦ by
      cases r with
      | zero => exact (T n).hDef.zero_bracket.symm
      | succ r => exact ((T n).hVanish (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) hr).1.symm
    have hΦ_eq : ∀ r ≤ n, ΦLim r = (T n).Φs r :=
      fun r hr ↦ (rigidityTower_Φs_eq_of_le hN hH2 hDef₀ hr).symm
    refine (Finset.sum_congr rfl fun ij hij ↦ ?_).trans
      (((T n).hIso.map_bracket n x y).trans (Finset.sum_congr rfl fun pk hpk ↦
        Finset.sum_congr rfl fun ij hij ↦ ?_))
    · have := mem_antidiagonal.mp hij; rw [hΦ_eq ij.1 (by omega), hμ_eq ij.2 (by omega)]
    · have := mem_antidiagonal.mp hpk; have := mem_antidiagonal.mp hij
      rw [hΦ_eq ij.2 (by omega), hΦ_eq pk.2 (by omega)]
  · have hN_eq : ∀ r ≤ n, trivialOpSeries N r = (T n).Ns r := fun r hr ↦ by
      cases r with
      | zero => exact (T n).hDef.zero_op.symm
      | succ r => exact ((T n).hVanish (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) hr).2.symm
    have hΦ_eq : ∀ r ≤ n, ΦLim r = (T n).Φs r :=
      fun r hr ↦ (rigidityTower_Φs_eq_of_le hN hH2 hDef₀ hr).symm
    refine (Finset.sum_congr rfl fun ij hij ↦ ?_).trans
      (((T n).hIso.map_op n).trans (Finset.sum_congr rfl fun ij hij ↦ ?_))
    · have := mem_antidiagonal.mp hij; rw [hΦ_eq ij.1 (by omega), hN_eq ij.2 (by omega)]
    · have := mem_antidiagonal.mp hij; rw [hΦ_eq ij.2 (by omega)]

end Rigidity

/-! ### Intended-domain witnesses on `DemirLeibniz ℝ` -/

namespace DemirLeibniz

section DeformationWitnesses

/-- Linearly shifted operator series `N + t • id` (`0 ↦ N`, `1 ↦ id`, `n + 2 ↦ 0`). -/
def shiftOpSeries {R : Type u} [CommRing R] (N : DemirLeibniz R →ₗ[R] DemirLeibniz R) :
    ℕ → (DemirLeibniz R →ₗ[R] DemirLeibniz R)
  | 0 => N
  | 1 => LinearMap.id
  | _ + 2 => 0

@[simp] theorem shiftOpSeries_zero {R : Type u} [CommRing R]
    (N : DemirLeibniz R →ₗ[R] DemirLeibniz R) : shiftOpSeries N 0 = N := rfl
@[simp] theorem shiftOpSeries_one {R : Type u} [CommRing R]
    (N : DemirLeibniz R →ₗ[R] DemirLeibniz R) : shiftOpSeries N 1 = LinearMap.id := rfl
@[simp] theorem shiftOpSeries_add_two {R : Type u} [CommRing R]
    (N : DemirLeibniz R →ₗ[R] DemirLeibniz R) (n : ℕ) : shiftOpSeries N (n + 2) = 0 := rfl

/-- Concrete non-constant formal deformation witness on `DemirLeibniz ℝ` equipped with the
non-scalar Nijenhuis operator `matOp 1 1 0 0`:
`(trivialBracketSeries ℝ (DemirLeibniz ℝ), shiftOpSeries (matOp 1 1 0 0))` has nonzero linear term
and satisfies `IsFormalDeformation`. -/
theorem formalDeformation_shift_witness :
    let N : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ := matOp 1 1 0 0
    IsNijenhuisOp N ∧ shiftOpSeries N 1 ≠ 0 ∧
      IsFormalDeformation N (trivialBracketSeries ℝ (DemirLeibniz ℝ)) (shiftOpSeries N) := by
  intro N
  have hN : IsNijenhuisOp N :=
    (isNijenhuisOp_matOp_real_iff 1 1 0 0).mpr ⟨rfl, Or.inr (by norm_num)⟩
  have hlin : shiftOpSeries N 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f ↦ f (e₁ ℝ) 0) h; simp at h1
  refine ⟨hN, hlin, ?_⟩
  let hTriv := isFormalDeformation_trivial hN; rw [isFormalDeformation_iff_formalSeriesModule]
  have hsplit (z : FormalSeriesModule ℝ (DemirLeibniz ℝ)) :
      FormalSeriesModule.seriesLinearMap (trivialOpSeries N) z + (PowerSeries.X : ℝ⟦X⟧) • z =
        FormalSeriesModule.seriesLinearMap (shiftOpSeries N) z := by
    refine FormalSeriesModule.ext fun n ↦ ?_; cases n with
    | zero => simp [PowerSeries.coeff_X]
    | succ n =>
      rw [FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_seriesLinearMap,
        FormalSeriesModule.coeff_seriesLinearMap, FormalSeriesModule.coeff_smul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have h1 : ∑ k ∈ Finset.range (n + 2), shiftOpSeries N k (z.coeff (n + 1 - k)) =
          N (z.coeff (n + 1)) + z.coeff n := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range n,
            shiftOpSeries N (k + 2) (z.coeff (n + 1 - (k + 2))) = 0 := by simp
        rw [hrest, zero_add]; simp; abel
      have h2 : ∑ k ∈ Finset.range (n + 2), trivialOpSeries N k (z.coeff (n + 1 - k)) =
          N (z.coeff (n + 1)) := by rw [Finset.sum_range_succ']; simp
      have h3 : ∑ k ∈ Finset.range (n + 2),
          PowerSeries.coeff k (PowerSeries.X : ℝ⟦X⟧) • z.coeff (n + 1 - k) = z.coeff n := by
        rw [Finset.sum_eq_single 1]
        · simp [PowerSeries.coeff_X]
        · intro k _ hk1; simp [PowerSeries.coeff_X, hk1]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
      rw [h1, h2, h3]
  refine ⟨rfl, rfl, ((isFormalDeformation_iff_formalSeriesModule N _ _).mp hTriv).2.2.1, ?_⟩
  intro x y; have hOp : IsNijenhuisOp
      (FormalDeformationAlgebra.deformedSeriesOp hTriv + (PowerSeries.X : ℝ⟦X⟧) • LinearMap.id) :=
    (isNijenhuisOp_add_smul_id_iff (FormalDeformationAlgebra.deformedSeriesOp hTriv)
      (PowerSeries.X : ℝ⟦X⟧)).mpr (FormalDeformationAlgebra.isNijenhuisOp_deformedSeriesOp hTriv)
  simpa only [FormalDeformationAlgebra.lie_val, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, FormalDeformationAlgebra.add_val, FormalDeformationAlgebra.sub_val,
    FormalDeformationAlgebra.smul_val, FormalDeformationAlgebra.deformedSeriesOp_val,
    hsplit] using congrArg FormalDeformationAlgebra.val (hOp.map_lie_eq ⟨x⟩ ⟨y⟩)

/-- Concrete formal-shear deformation witness on `DemirLeibniz ℝ` with non-scalar base Nijenhuis
operator `N = matOp 1 1 0 0`: conjugating the trivial deformation by `shearSeries 1 (matOp 0 0 1 0)`
produces a genuine formal deformation with both `μ' 1 ≠ 0` and `Nt' 1 ≠ 0` that is formally
equivalent to the trivial deformation and has zero infinitesimal cohomology class. -/
theorem shearedDeformation_witness :
    let N : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ := matOp 1 1 0 0
    let ψ := shearSeries 1 (matOp (0 : ℝ) 0 1 0)
    let μ' := conjBracket (trivialBracketSeries ℝ (DemirLeibniz ℝ)) ψ
    let Nt' := conjOp (trivialOpSeries N) ψ
    ∃ (hDef' : IsFormalDeformation N μ' Nt')
      (hTriv : IsFormalDeformation N (trivialBracketSeries ℝ (DemirLeibniz ℝ)) (trivialOpSeries N)),
      μ' 1 ≠ 0 ∧ Nt' 1 ≠ 0 ∧
        FormalDeformationEquiv (trivialBracketSeries ℝ (DemirLeibniz ℝ)) (trivialOpSeries N)
          μ' Nt' ∧ hDef'.infinitesimalClass = hTriv.infinitesimalClass := by
  intro N ψ μ' Nt'
  have hN : IsNijenhuisOp N :=
    (isNijenhuisOp_matOp_real_iff 1 1 0 0).mpr ⟨rfl, Or.inr (by norm_num)⟩
  let hTriv := isFormalDeformation_trivial hN
  have hψ0 : ψ 0 = LinearMap.id := shearSeries_zero 1 _
  have hIso := isFormalIsomorphism_conj (trivialBracketSeries ℝ (DemirLeibniz ℝ))
    (trivialOpSeries N) hψ0
  have hDef' : IsFormalDeformation N μ' Nt' := hTriv.conj hψ0
  refine ⟨hDef', hTriv, ?_, ?_, ⟨ψ, hIso⟩, (hIso.infinitesimalClass_eq hTriv hDef').symm⟩
  · intro hμ0; have hsub := hIso.infinitesimal_bracket_sub_eq_d1 hTriv hDef'
    rw [hμ0, trivialBracketSeries_succ, sub_zero] at hsub
    have heval := congrArg (fun ω ↦ ω (e₁ ℝ) (e₁ ℝ) 0) hsub.symm
    have hψ1 : ψ 1 = -matOp (0 : ℝ) 0 1 0 := shearSeries_self le_rfl _
    simp [hψ1, LeibnizBimodule.d1_apply, LeibnizBimodule.adjoint_lact_apply,
      LeibnizBimodule.adjoint_ract_apply] at heval
  · intro hN0; have hsub := hIso.infinitesimal_op_sub_eq_neg_curriedPhi1 hTriv hDef'
    rw [hN0, trivialOpSeries_succ, sub_zero] at hsub
    have heval := congrArg (fun g ↦ g (e₁ ℝ) 0) hsub.symm
    have hψ1 : ψ 1 = -matOp (0 : ℝ) 0 1 0 := shearSeries_self le_rfl _
    simp [hψ1, N] at heval

/-- Negative witness on `DemirLeibniz ℝ`: perturbing `(DemirLeibniz ℝ, matOp 1 1 0 0)` in degree `1`
by `Nt 1 = matOp 0 0 1 0` while keeping the bracket undeformed violates the degree-`1` Nijenhuis
cocycle equation on `(e₂ ℝ, e₂ ℝ)`, hence fails `IsFormalDeformation`. -/
theorem not_isFormalDeformation_matOp_linear :
    let N : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ := matOp 1 1 0 0
    let Nt : ℕ → (DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ) :=
      fun n ↦ if n = 0 then N else if n = 1 then matOp 0 0 1 0 else 0
    ¬ IsFormalDeformation N (trivialBracketSeries ℝ (DemirLeibniz ℝ)) Nt := by
  intro N Nt hDef
  have hop := congrArg (fun ω ↦ ω (e₂ ℝ) (e₂ ℝ) 0) hDef.infinitesimal_op_cocycle_eq_zero
  have hNt1 : Nt 1 = matOp 0 0 1 0 := rfl; simp [hNt1, N] at hop

end DeformationWitnesses

end DemirLeibniz

end Papers.arxiv_2306_06428
