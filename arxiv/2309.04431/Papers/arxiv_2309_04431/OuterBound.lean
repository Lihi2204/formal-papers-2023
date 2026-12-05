module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2309_04431.AchievableRates

/-!
# An Outer Bound for the Achievable Rate Region

This module formalizes Section 4 (`\label{s:outer}`, `FFAK.tex:735-974`) of
F. R. Kschischang, F. Manganiello, A. Ravagnani, and K. Savary, *External Codes for Multiple
Unicast Networks via Interference Alignment* (`arXiv:2309.04431v1`):

1. **Invariance of matrix rank under field extension** (`rank_map_algebraMap`, Remark 20,
   `FFAK.tex:743-746`): for any field extension `K / Fq` and matrix `M ∈ Fq^{A × B}`,
   `(M.map (algebraMap Fq K)).rank = M.rank`, recalled via `Matrix.rank_map`.
2. **Fiber-kernel cardinality bound for linear maps** (`card_le_card_image_mul_card_ker`,
   Lemma 22, `FFAK.tex:771-783`): for any linear map `f : V →ₗ[K] W` and finite
   subset `A ⊆ V`, `|A| ≤ |f(A)| · |ker(f)|`.
3. **Single-user achievable rate region** (`LMUC.achievableRateRegionShot_of_n_eq_one`,
   `LMUC.achievableRateRegionShot_one_of_n_eq_one`, `prop21Counterexample_mem_shot_two`,
   `prop21Counterexample_not_mem_logGrid_one`, `prop21Counterexample_ne_logGrid_one`,
   Proposition 21, `FFAK.tex:753-765`): for `n = 1` and `m ≥ 1`,
   `ℛ_m(ℒ) = {α ∈ log_{q^m}(ℕ) | 0 ≤ α ≤ rank(F)}`, specializing for `m = 1` to `log_q(ℕ)`,
   together with a concrete `m = 2, q = 2` counterexample showing that `log_{q^m}(ℕ)` cannot be
   replaced by `log_q(ℕ)` when `m > 1`.
4. **Submatrix blocks, Claim A, and the outer bound** (`LMUC.submatrixBlock`,
   `LMUC.submatrixLinearMap`, `LMUC.prod_card_erase_le_card_fanOutWord_mul_card_ker`,
   `LMUC.outerBound_sum_le`, `LMUC.outerBound_sum_le_inf'`, Notation 23, Claim A `\label{cla}`,
   and Theorem 24 `\label{upperBound}`, `FFAK.tex:792-858`).
5. **Examples 25 and 26** (`example25_outerBound`, `example25_rate_two_one_mem`,
   `example25_rate_one_two_mem`, `example26_outerBound`,
   `FFAK.tex:864-973`).
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

/-- Noncomputable `Fintype` instance on the kernel of a linear map out of a finite module. -/
noncomputable scoped instance instFintypeLinearMapKer {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Finite M] (f : M →ₗ[R] N) : Fintype (LinearMap.ker f) :=
  Fintype.ofFinite (LinearMap.ker f)

/-! ### 1. Remark 20: Invariance of Matrix Rank Under Field Extension (`FFAK.tex:743-746`) -/

/-- **Remark 20 (`FFAK.tex:743-746`)**: For any field extension `K / Fq` and any matrix
`M ∈ Fq^{A × B}`, the `K`-rank of `M` equals its `Fq`-rank. -/
theorem rank_map_algebraMap {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    {A B : Type*} [Finite A] [Fintype B] (M : Matrix A B Fq) :
    (M.map (algebraMap Fq K)).rank = M.rank :=
  Matrix.rank_map M (algebraMap Fq K)

/-- For any matrix `N : Matrix A B K` over a field `K`, the dimension of the range of
`N.vecMulLinear` equals `N.rank`. -/
theorem finrank_range_vecMulLinear {K : Type*} [Field K]
    {A B : Type*} [Fintype A] [Fintype B] (N : Matrix A B K) :
    Module.finrank K (LinearMap.range N.vecMulLinear) = N.rank := by
  have heq : N.vecMulLinear = Nᵀ.mulVecLin := by ext v b; simp
  rw [heq, ← Matrix.rank, Matrix.rank_transpose]

/-- If a matrix `M` over a field has at least one nonzero entry, then `1 ≤ M.rank`. -/
theorem one_le_rank_of_ne_zero {Fq : Type*} [Field Fq] {A B : Type*} [Fintype B]
    {M : Matrix A B Fq} (a : A) (b : B) (hab : M a b ≠ 0) :
    1 ≤ M.rank := by
  classical
  by_contra h
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h)
  have hmem : M.mulVecLin (Pi.single b 1) ∈ (⊥ : Submodule Fq (A → Fq)) :=
    hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single b 1)
  rw [Submodule.mem_bot] at hmem
  have ha := congrFun hmem a
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Pi.zero_apply] at ha
  exact hab ha

/-! ### 2. Lemma 22: Fiber-Kernel Cardinality Inequality (`\label{lll}`, `FFAK.tex:771-783`) -/

/-- **Lemma 22 (`\label{lll}`, `FFAK.tex:771-783`)**: Let `V, W` be linear spaces over `K` and
`f : V →ₗ[K] W` be a `K`-linear map. For every finite subset `A ⊆ V`,
`|A| ≤ |f(A)| · |ker(f)|`. -/
theorem card_le_card_image_mul_card_ker {K V W : Type*} [Ring K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    [Finite V] [DecidableEq W] (f : V →ₗ[K] W) (A : Finset V) :
    A.card ≤ (A.image f).card * Fintype.card (LinearMap.ker f) := by
  cases nonempty_fintype V; classical
  rw [mul_comm]
  refine Finset.card_le_mul_card_image A (Fintype.card (LinearMap.ker f)) fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨a₀, _, rfl⟩
  let g : {a // a ∈ A.filter (fun a ↦ f a = f a₀)} → LinearMap.ker f :=
    fun a ↦ ⟨a.1 - a₀, by rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp a.2).2, sub_self]⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective g
    (fun _ _ h ↦ Subtype.ext (sub_left_injective (congrArg Subtype.val h)))

/-! ### 3. Proposition 21: Single-User Achievable Rate Region (`FFAK.tex:753-765`) -/

namespace LMUC

variable {Fq : Type*} [Field Fq] [Fintype Fq] (L : LMUC Fq)

/-- When `L.n = 1`, the fan-out set `Fan_i(x, C)` of any word `x` is the singleton
`{actMatrix x (L.block i i)}`. -/
theorem fanOutWord_of_n_eq_one (h1 : L.n = 1) (m : ℕ) (C : L.ExternalCode m)
    (i : Fin L.n) (x : Fin (L.s i) → extField Fq m) :
    L.fanOutWord C i x = {actMatrix x (L.block i i)} := by
  have herase : (Finset.univ : Finset (Fin L.n)).erase i = ∅ := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
      not_not]; omega
  ext y
  rw [L.mem_fanOutWord_iff_sum, Finset.mem_singleton, herase]
  simp only [Finset.sum_empty, add_zero]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨fun _ ↦ 0, fun j hj ↦ False.elim (hj (by omega)), h.symm⟩⟩

omit [Fintype Fq] in
/-- When `L.n = 1`, the rank of the unique block `L.block i i` equals `L.F.rank`. -/
theorem rank_block_of_n_eq_one (h1 : L.n = 1) (i : Fin L.n) :
    (L.block i i).rank = L.F.rank := by
  let eRow : Fin (L.s i) ≃ (Σ k : Fin L.n, Fin (L.s k)) :=
    { toFun := fun a ↦ ⟨i, a⟩
      invFun := fun p ↦ Fin.cast (congrArg L.s (by omega)) p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, _⟩ ↦ by
        have hk : k = i := by omega
        subst hk; rfl }
  let eCol : Fin (L.t i) ≃ (Σ k : Fin L.n, Fin (L.t k)) :=
    { toFun := fun b ↦ ⟨i, b⟩
      invFun := fun p ↦ Fin.cast (congrArg L.t (by omega)) p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, _⟩ ↦ by
        have hk : k = i := by omega
        subst hk; rfl }
  have hsub : L.F.submatrix eRow eCol = L.block i i := rfl
  rw [← hsub, Matrix.rank_submatrix]

/-- **Proposition 21 (`FFAK.tex:753-765`)**: If `L.n = 1` and `m ≥ 1`, then the `m`-shot achievable
rate region is `ℛ_m(ℒ) = {α ∈ log_{q^m}(ℕ) | 0 ≤ α ≤ rank(F)}`. -/
theorem achievableRateRegionShot_of_n_eq_one {m : ℕ} (hm : 1 ≤ m) (h1 : L.n = 1) :
    L.achievableRateRegionShot m =
      {α ∈ logGrid (Fintype.card Fq) L.n m |
        ∀ i : Fin L.n, 0 ≤ α i ∧ α i ≤ (L.F.rank : ℝ)} := by
  let i₀ : Fin L.n := ⟨0, by omega⟩
  let M := (L.block i₀ i₀).map (algebraMap Fq (extField Fq m))
  let f := M.vecMulLinear
  have hcard_range : Fintype.card (LinearMap.range f) = (Fintype.card Fq ^ m) ^ L.F.rank := by
    rw [Module.card_eq_pow_finrank (K := extField Fq m) (V := LinearMap.range f),
      card_extField Fq hm, finrank_range_vecMulLinear, rank_map_algebraMap,
      L.rank_block_of_n_eq_one h1 i₀]
  have hb : (1 : ℝ) < (Fintype.card Fq : ℝ) ^ m := one_lt_card_pow (Fq := Fq) hm
  have hlog_pow : Real.logb ((Fintype.card Fq : ℝ) ^ m)
      (((Fintype.card Fq : ℝ) ^ m) ^ L.F.rank) = (L.F.rank : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  ext α; constructor
  · intro hα
    refine ⟨L.achievableRateRegionShot_subset_logGrid m hα, fun i ↦
      ⟨L.achievableRateRegionShot_nonneg hm hα i, ?_⟩⟩
    rw [L.mem_achievableRateRegionShot_iff] at hα
    rcases hα with ⟨C, hC, hne, hα_eq⟩
    have hi : i = i₀ := by omega
    subst hi
    have hinj : Set.InjOn f (C i₀) := fun x₁ hx₁ x₂ hx₂ hfx ↦ by
      by_contra hne'
      have hdisj := (L.isUnambiguous_iff C).mp hC i₀ hx₁ hx₂ hne'
      rw [L.fanOutWord_of_n_eq_one h1 m C i₀ x₁, L.fanOutWord_of_n_eq_one h1 m C i₀ x₂,
        Finset.disjoint_singleton] at hdisj
      exact hdisj (by simpa [f, M, actMatrix_eq_vecMul] using hfx)
    have hle_img : (C i₀).card ≤ Fintype.card (LinearMap.range f) := by
      rw [← Finset.card_image_of_injOn hinj, ← Fintype.card_coe]
      let emb : {y // y ∈ (C i₀).image f} → LinearMap.range f := fun y ↦
        ⟨y.1, by rcases Finset.mem_image.mp y.2 with ⟨x, _, hfx⟩; exact ⟨x, hfx⟩⟩
      exact Fintype.card_le_of_injective emb
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : LinearMap.range f → _) h))
    rw [hcard_range] at hle_img; rw [hα_eq i₀]
    have hpos : (0 : ℝ) < ((C i₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne i₀))
    have hpow_pos : (0 : ℝ) < (((Fintype.card Fq : ℝ) ^ m) ^ L.F.rank) :=
      pow_pos (zero_lt_one.trans hb) _
    have hlog := (Real.strictMonoOn_logb hb).monotoneOn
      (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr hpow_pos) (by exact_mod_cast hle_img)
    rwa [hlog_pow] at hlog
  · rintro ⟨hgrid, hbounds⟩
    have hmem (y : LinearMap.range f) : ∃ x, f x = y.1 := LinearMap.mem_range.mp y.2
    let sec : LinearMap.range f ↪ (Fin (L.s i₀) → extField Fq m) :=
      { toFun := fun y ↦ (hmem y).choose
        inj' := fun y₁ y₂ h ↦ Subtype.ext <| by
          rw [← (hmem y₁).choose_spec, ← (hmem y₂).choose_spec]; exact congrArg f h }
    let C₀ : Finset (Fin (L.s i₀) → extField Fq m) :=
      (Finset.univ : Finset (LinearMap.range f)).map sec
    let castVec (i : Fin L.n) :
        (Fin (L.s i₀) → extField Fq m) ↪ (Fin (L.s i) → extField Fq m) :=
      { toFun := fun v a ↦ v (Fin.cast (congrArg L.s (by omega : i = i₀)) a)
        inj' := fun u v h ↦ funext fun a ↦ by
          simpa using congrFun h (Fin.cast (congrArg L.s (by omega : i₀ = i)) a) }
    let Cmax : L.ExternalCode m := fun i ↦ C₀.map (castVec i)
    have hmax_mem : (fun _ : Fin L.n ↦ (L.F.rank : ℝ)) ∈ L.achievableRateRegionShot m := by
      rw [L.mem_achievableRateRegionShot_iff]
      refine ⟨Cmax, (L.isUnambiguous_iff Cmax).mpr ?_,
        fun _ ↦ by simp [Cmax, C₀, Finset.univ_nonempty], fun i ↦ ?_⟩
      · intro i x₁ x₂ hx₁ hx₂ hne
        have hi : i = i₀ := by omega
        subst hi
        rw [L.fanOutWord_of_n_eq_one h1 m Cmax i₀ x₁, L.fanOutWord_of_n_eq_one h1 m Cmax i₀ x₂,
          Finset.disjoint_singleton]
        rcases Finset.mem_map.mp hx₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨u₂, hu₂, rfl⟩
        rcases Finset.mem_map.mp hu₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_map.mp hu₂ with ⟨y₂, _, rfl⟩
        have hcast₁ : castVec i₀ (sec y₁) = sec y₁ := rfl
        have hcast₂ : castVec i₀ (sec y₂) = sec y₂ := rfl
        rw [hcast₁, hcast₂] at hne ⊢
        intro hact; apply hne; congr 1; apply Subtype.ext
        have hf₁ : actMatrix (sec y₁) (L.block i₀ i₀) = y₁.1 := by
          rw [actMatrix_eq_vecMul]; exact (hmem y₁).choose_spec
        have hf₂ : actMatrix (sec y₂) (L.block i₀ i₀) = y₂.1 := by
          rw [actMatrix_eq_vecMul]; exact (hmem y₂).choose_spec
        rw [← hf₁, ← hf₂, hact]
      · have hcard_i : (Cmax i).card = (Fintype.card Fq ^ m) ^ L.F.rank := by
          dsimp only [Cmax, C₀]
          rw [Finset.card_map, Finset.card_map, Finset.card_univ, hcard_range]
        rw [hcard_i, Nat.cast_pow, Nat.cast_pow, hlog_pow]
    exact L.achievableRateRegionShot_mono hm hmax_mem hgrid (fun i ↦ (hbounds i).2)

/-- **Proposition 21 for `m = 1` (`FFAK.tex:753-757`)**: When `m = 1` and `L.n = 1`,
`ℛ₁(ℒ) = {α ∈ log_q(ℕ) | 0 ≤ α ≤ rank(F)}`. -/
theorem achievableRateRegionShot_one_of_n_eq_one (h1 : L.n = 1) :
    L.achievableRateRegionShot 1 =
      {α ∈ logGrid (Fintype.card Fq) L.n 1 |
        ∀ i : Fin L.n, 0 ≤ α i ∧ α i ≤ (L.F.rank : ℝ)} :=
  L.achievableRateRegionShot_of_n_eq_one le_rfl h1

end LMUC

/-- Single-user `2`-LMUC `ℒ = (1, (1), (1), (1))` over `𝔽_2` used to illustrate why
`log_{q^m}(ℕ)` is required in Proposition 21 when `m > 1`. -/
abbrev prop21CounterexampleLMUC : LMUC (ZMod 2) :=
  LMUC.ofBlocks 1 le_rfl (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ _ ↦ Matrix.of ![![1]])

/-- The transfer matrix of `prop21CounterexampleLMUC` has rank `1`. -/
theorem prop21Counterexample_rank : prop21CounterexampleLMUC.F.rank = 1 := by
  rw [← prop21CounterexampleLMUC.rank_block_of_n_eq_one rfl 0]
  have h1 : prop21CounterexampleLMUC.block 0 0 = (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [h1, Matrix.rank_one, Fintype.card_fin]

/-- For `m = 2` and `q = 2`, the rate `1 / 2 = log_4(2)` belongs to
`prop21CounterexampleLMUC.achievableRateRegionShot 2` and satisfies `0 ≤ 1 / 2 ≤ rank(F) = 1`. -/
theorem prop21Counterexample_mem_shot_two :
    (fun _ : Fin prop21CounterexampleLMUC.n ↦ (1 / 2 : ℝ)) ∈
      prop21CounterexampleLMUC.achievableRateRegionShot 2 := by
  rw [prop21CounterexampleLMUC.achievableRateRegionShot_of_n_eq_one (by decide) rfl]
  refine ⟨(mem_logGrid_iff (Fintype.card (ZMod 2)) prop21CounterexampleLMUC.n 2 _).mpr
    ⟨fun _ ↦ 2, fun _ ↦ Nat.le_add_left 1 1, fun _ ↦ ?_⟩, fun _ ↦ ⟨by norm_num, ?_⟩⟩
  · rw [ZMod.card 2, ← Real.inv_logb]
    change (1 / 2 : ℝ) = (Real.logb (2 : ℝ) ((2 : ℝ) ^ (2 : ℕ)))⁻¹
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  · rw [prop21Counterexample_rank]; norm_num

/-- However, `1 / 2 ∉ log_2(ℕ)` (`logGrid 2 1 1`), showing that `log_{q^m}(ℕ)` is required in
Proposition 21 when `m > 1`. -/
theorem prop21Counterexample_not_mem_logGrid_one :
    (fun _ : Fin prop21CounterexampleLMUC.n ↦ (1 / 2 : ℝ)) ∉
      logGrid (Fintype.card (ZMod 2)) prop21CounterexampleLMUC.n 1 := by
  rw [mem_logGrid_iff]
  rintro ⟨u, hu, hlog⟩
  have h0 := hlog 0
  rw [ZMod.card 2, pow_one] at h0
  change (1 / 2 : ℝ) = Real.logb 2 (u 0 : ℝ) at h0
  rcases eq_or_lt_of_le (hu 0) with heq | hlt
  · rw [← heq] at h0; norm_num at h0
  · have h2 : (2 : ℝ) ≤ (u 0 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hmono := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (u 0 : ℝ))) h2
    rw [Real.logb_self_eq_one (by norm_num), ← h0] at hmono
    linarith

/-- Consequently, for `m = 2` and `q = 2`, `ℛ_2(ℒ) ≠ {α ∈ log_2(ℕ) | 0 ≤ α ≤ rank(F)}`, refuting
the literal `log_q(ℕ)` grid in Proposition 21 (`FFAK.tex:756`). -/
theorem prop21Counterexample_ne_logGrid_one :
    prop21CounterexampleLMUC.achievableRateRegionShot 2 ≠
      {α ∈ logGrid (Fintype.card (ZMod 2)) prop21CounterexampleLMUC.n 1 |
        ∀ i : Fin prop21CounterexampleLMUC.n,
          0 ≤ α i ∧ α i ≤ (prop21CounterexampleLMUC.F.rank : ℝ)} := by
  intro heq
  have hmem := prop21Counterexample_mem_shot_two
  rw [heq] at hmem
  exact prop21Counterexample_not_mem_logGrid_one hmem.1

/-! ### 4. Notation 23, Claim A, and Theorem 24 (`FFAK.tex:792-858`) -/

namespace LMUC

variable {Fq : Type*} (L : LMUC Fq)

/-- Row index type of the submatrix `F_{I, j}` from Notation 23 (`FFAK.tex:792-794`). -/
abbrev SubmatrixRow (I : Finset (Fin L.n)) : Type :=
  {p : Σ i : Fin L.n, Fin (L.s i) // p.1 ∈ I}

/-- Canonical equivalence `(Σ i : I, Fin (L.s i.1)) ≃ L.SubmatrixRow I`. -/
def submatrixRowEquiv (I : Finset (Fin L.n)) :
    (Σ i : I, Fin (L.s i.1)) ≃ L.SubmatrixRow I where
  toFun p := ⟨⟨p.1.1, p.2⟩, p.1.2⟩
  invFun p := ⟨⟨p.1.1, p.2⟩, p.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- The number of rows of `F_{I, j}` is `∑ i ∈ I, L.s i`. -/
theorem card_submatrixRow (I : Finset (Fin L.n)) :
    Fintype.card (L.SubmatrixRow I) = ∑ i ∈ I, L.s i := by
  rw [← Fintype.card_congr (L.submatrixRowEquiv I), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach I L.s

/-- **Notation 23 (`FFAK.tex:792-794`)**: For `I ⊆ {1, …, n}` and `j ∈ {1, …, n}`, `F_{I, j}` is
the submatrix of `F` formed by the blocks `F_{i, j}` as `i` ranges over `I`. -/
def submatrixBlock (I : Finset (Fin L.n)) (j : Fin L.n) :
    Matrix (L.SubmatrixRow I) (Fin (L.t j)) Fq :=
  fun p b ↦ L.F p.1 ⟨j, b⟩

@[simp]
theorem submatrixBlock_apply (I : Finset (Fin L.n)) (j : Fin L.n)
    (p : L.SubmatrixRow I) (b : Fin (L.t j)) :
    L.submatrixBlock I j p b = L.F p.1 ⟨j, b⟩ := by
  rfl

/-- Currying equivalence between `(∀ i : I, Fin (L.s i.1) → E)` and `L.SubmatrixRow I → E`. -/
def submatrixVecEquiv {E : Type*} (I : Finset (Fin L.n)) :
    (∀ i : I, Fin (L.s i.1) → E) ≃ (L.SubmatrixRow I → E) where
  toFun u p := u ⟨p.1.1, p.2⟩ p.1.2
  invFun v i a := v ⟨⟨i.1, a⟩, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restriction of a full source input tuple `c : ∀ i, Fin (L.s i) → E` to the rows indexed by
`I`. -/
def restrictSubmatrixVec {E : Type*} (I : Finset (Fin L.n))
    (c : ∀ i : Fin L.n, Fin (L.s i) → E) : L.SubmatrixRow I → E :=
  fun p ↦ c p.1.1 p.1.2

/-- Action of `L.submatrixBlock I j` on a curried family `u : ∀ i : I, Fin (L.s i.1) → E`. -/
theorem actMatrix_submatrixVecEquiv [CommSemiring Fq] {E : Type*} [AddCommMonoid E] [Module Fq E]
    (I : Finset (Fin L.n)) (j : Fin L.n) (u : ∀ i : I, Fin (L.s i.1) → E) :
    actMatrix (L.submatrixVecEquiv I u) (L.submatrixBlock I j) =
      ∑ i : I, actMatrix (u i) (L.block i.1 j) := by
  ext b
  rw [actMatrix_apply, ← (L.submatrixRowEquiv I).sum_comp, Fintype.sum_sigma, Finset.sum_apply]
  rfl

/-- Action of `L.submatrixBlock I j` on the restriction of `c` to `I` equals
`∑ i ∈ I, actMatrix (c i) (L.block i j)`. -/
theorem actMatrix_restrictSubmatrixVec [CommSemiring Fq] {E : Type*}
    [AddCommMonoid E] [Module Fq E] (I : Finset (Fin L.n)) (j : Fin L.n)
    (c : ∀ i : Fin L.n, Fin (L.s i) → E) :
    actMatrix (L.restrictSubmatrixVec I c) (L.submatrixBlock I j) =
      ∑ i ∈ I, actMatrix (c i) (L.block i j) := by
  ext b
  rw [actMatrix_apply, ← (L.submatrixRowEquiv I).sum_comp, Fintype.sum_sigma,
    Finset.sum_apply, ← Finset.sum_coe_sort I (fun i ↦ actMatrix (c i) (L.block i j) b)]
  rfl

variable [Field Fq] [Fintype Fq]

/-- **Notation 23 (`FFAK.tex:792-794` & `847-852`)**: The `𝔽_{q^m}`-linear map
`v ↦ v F_{I, j}` associated with the submatrix `F_{I, j}`. -/
noncomputable def submatrixLinearMap (m : ℕ) (I : Finset (Fin L.n)) (j : Fin L.n) :
    (L.SubmatrixRow I → extField Fq m) →ₗ[extField Fq m] (Fin (L.t j) → extField Fq m) :=
  Matrix.vecMulLinear ((L.submatrixBlock I j).map (algebraMap Fq (extField Fq m)))

/-- `L.submatrixLinearMap m I j` acts by `actMatrix v (L.submatrixBlock I j)`. -/
theorem submatrixLinearMap_apply (m : ℕ) (I : Finset (Fin L.n)) (j : Fin L.n)
    (v : L.SubmatrixRow I → extField Fq m) :
    L.submatrixLinearMap m I j v = actMatrix v (L.submatrixBlock I j) :=
  (actMatrix_eq_vecMul v (L.submatrixBlock I j)).symm

/-- The cardinality of the range of `L.submatrixLinearMap m I j` is
`(Fintype.card Fq ^ m) ^ (L.submatrixBlock I j).rank`. -/
theorem card_range_submatrixLinearMap {m : ℕ} (hm : 1 ≤ m) (I : Finset (Fin L.n)) (j : Fin L.n) :
    Fintype.card (LinearMap.range (L.submatrixLinearMap m I j)) =
      (Fintype.card Fq ^ m) ^ (L.submatrixBlock I j).rank := by
  rw [Module.card_eq_pow_finrank (K := extField Fq m)
      (V := LinearMap.range (L.submatrixLinearMap m I j)),
    card_extField Fq hm, submatrixLinearMap, finrank_range_vecMulLinear, rank_map_algebraMap]

/-- By rank-nullity and Remark 20, the dimension of `ker(F_{I, j})` over `𝔽_{q^m}` is
`(∑ i ∈ I, L.s i) - rank(F_{I, j})` (`FFAK.tex:839`). -/
theorem finrank_ker_submatrixLinearMap (m : ℕ) (I : Finset (Fin L.n)) (j : Fin L.n) :
    Module.finrank (extField Fq m) (LinearMap.ker (L.submatrixLinearMap m I j)) =
      (∑ i ∈ I, L.s i) - (L.submatrixBlock I j).rank := by
  have hr : Module.finrank (extField Fq m) (LinearMap.range (L.submatrixLinearMap m I j)) =
      (L.submatrixBlock I j).rank := by
    rw [submatrixLinearMap, finrank_range_vecMulLinear, rank_map_algebraMap]
  have hrn := (L.submatrixLinearMap m I j).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, L.card_submatrixRow I, hr] at hrn
  omega

/-- The cardinality of `ker(F_{I, j})` over `𝔽_{q^m}` is
`(Fintype.card Fq ^ m) ^ ((∑ i ∈ I, L.s i) - rank(F_{I, j}))`. -/
theorem card_ker_submatrixLinearMap {m : ℕ} (hm : 1 ≤ m) (I : Finset (Fin L.n)) (j : Fin L.n) :
    Fintype.card (LinearMap.ker (L.submatrixLinearMap m I j)) =
      (Fintype.card Fq ^ m) ^ ((∑ i ∈ I, L.s i) - (L.submatrixBlock I j).rank) := by
  rw [Module.card_eq_pow_finrank (K := extField Fq m)
      (V := LinearMap.ker (L.submatrixLinearMap m I j)),
    card_extField Fq hm, L.finrank_ker_submatrixLinearMap m I j]

/-- **Claim A (`\label{cla}`, `FFAK.tex:820-825` & `846-857`)**: For any `m`-code `C`, any subset
`I ⊆ {1, …, n}` with `C_i` nonempty for `i ∉ I`, any `j ∈ I`, and any `x ∈ 𝔽_{q^m}^{s_j}`,
`∏_{k ∈ I \ {j}} |C_k| ≤ |Fan_j(x, C)| · |ker(F_{I \ {j}, j})|`. -/
theorem prod_card_erase_le_card_fanOutWord_mul_card_ker (m : ℕ) (C : L.ExternalCode m)
    (I : Finset (Fin L.n)) (hC : ∀ i ∉ I, (C i).Nonempty)
    (j : Fin L.n) (x : Fin (L.s j) → extField Fq m) :
    (∏ k ∈ I.erase j, (C k).card) ≤
      (L.fanOutWord C j x).card *
        Fintype.card (LinearMap.ker (L.submatrixLinearMap m (I.erase j) j)) := by
  let J := I.erase j
  let g := L.submatrixLinearMap m J j
  let P : Finset (∀ i : J, Fin (L.s i.1) → extField Fq m) := Fintype.piFinset (fun i : J ↦ C i.1)
  let A : Finset (L.SubmatrixRow J → extField Fq m) := P.map (L.submatrixVecEquiv J).toEmbedding
  have hA_card : A.card = ∏ k ∈ J, (C k).card := by
    rw [Finset.card_map, Fintype.card_piFinset]; exact Finset.prod_coe_sort J (fun k ↦ (C k).card)
  rw [← hA_card]
  refine (card_le_card_image_mul_card_ker g A).trans (Nat.mul_le_mul_right _ ?_)
  have hex : ∀ i : Fin L.n, ∃ c₀ : Fin (L.s i) → extField Fq m, i ∉ I → c₀ ∈ C i := fun i ↦
    if hi : i ∈ I then ⟨0, fun h ↦ False.elim (h hi)⟩
    else ⟨(hC i hi).choose, fun _ ↦ (hC i hi).choose_spec⟩
  choose c₀ hc₀ using hex
  let K := (Finset.univ.erase j) \ J
  let w₀ : Fin (L.t j) → extField Fq m :=
    actMatrix x (L.block j j) + ∑ k ∈ K, actMatrix (c₀ k) (L.block k j)
  have hsub : (A.image g).image (fun y ↦ w₀ + y) ⊆ L.fanOutWord C j x := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    rw [Fintype.mem_piFinset] at hu; rw [L.mem_fanOutWord_iff_sum]
    let c : ∀ k : Fin L.n, Fin (L.s k) → extField Fq m :=
      fun k ↦ if hk : k ∈ J then u ⟨k, hk⟩ else c₀ k
    refine ⟨c, fun k hkj ↦ ?_, ?_⟩
    · dsimp only [c]; split_ifs with hk
      · exact hu ⟨k, hk⟩
      · exact hc₀ k fun hkI ↦ hk (Finset.mem_erase.mpr ⟨hkj, hkI⟩)
    · rw [← Finset.sum_sdiff (Finset.erase_subset_erase j (Finset.subset_univ I))]
      have hsumJ : ∑ k ∈ J, actMatrix (c k) (L.block k j) = g (L.submatrixVecEquiv J u) := by
        rw [← Finset.sum_coe_sort]
        have hcongr : (∑ i : J, actMatrix (c i.1) (L.block i.1 j)) =
            ∑ i : J, actMatrix (u i) (L.block i.1 j) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [c, i.2]
        rw [hcongr]; dsimp only [g]
        rw [L.submatrixLinearMap_apply, L.actMatrix_submatrixVecEquiv]
      have hsumK : ∑ k ∈ K, actMatrix (c k) (L.block k j) =
          ∑ k ∈ K, actMatrix (c₀ k) (L.block k j) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [c, (Finset.mem_sdiff.mp hk).2]
      dsimp only [K] at hsumK; rw [hsumJ, hsumK]; dsimp only [w₀, K]; abel
  rw [← Finset.card_image_of_injective (A.image g) (add_right_injective w₀)]
  exact Finset.card_le_card hsub

/-- When all codebooks `C_i` for `i ∉ I` are singletons `{c₀ i}`, the `j`-th fan-out set
`Fan_j(C)` has cardinality at most `|range(F_{I, j})| = (q^m)^{rank(F_{I, j})}`
(`FFAK.tex:831-834`). -/
theorem card_fanOut_le_of_singleton_compl {m : ℕ} (hm : 1 ≤ m) (C : L.ExternalCode m)
    (I : Finset (Fin L.n)) (c₀ : ∀ i : Fin L.n, Fin (L.s i) → extField Fq m)
    (hsingle : ∀ i ∉ I, C i = {c₀ i}) (j : Fin L.n) :
    (L.fanOut C j).card ≤ (Fintype.card Fq ^ m) ^ (L.submatrixBlock I j).rank := by
  rw [← L.card_range_submatrixLinearMap hm I j]
  let z₀ : Fin (L.t j) → extField Fq m := ∑ k ∈ Finset.univ \ I, actMatrix (c₀ k) (L.block k j)
  have hmem_range :
      ∀ y ∈ L.fanOut C j, y - z₀ ∈ LinearMap.range (L.submatrixLinearMap m I j) := by
    intro y hy
    rcases (L.mem_fanOut_iff C j y).mp hy with ⟨x, hx, hyx⟩
    rcases (L.mem_fanOutWord_iff C j x y).mp hyx with ⟨c, rfl, hcj, rfl⟩
    refine ⟨L.restrictSubmatrixVec I c, ?_⟩
    rw [L.submatrixLinearMap_apply, L.actMatrix_restrictSubmatrixVec, L.channelOutput_eq_sum]
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ I)
      (f := fun k ↦ actMatrix (c k) (L.block k j))).symm
    have hcompl : ∑ k ∈ Finset.univ \ I, actMatrix (c k) (L.block k j) = z₀ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hck : c k ∈ C k := by
        by_cases hkj : k = j
        · subst hkj; exact hx
        · exact hcj k hkj
      rw [hsingle k (Finset.mem_sdiff.mp hk).2, Finset.mem_singleton] at hck
      rw [hck]
    rw [hsplit, hcompl, add_sub_cancel_left]
  let emb : {y // y ∈ L.fanOut C j} → LinearMap.range (L.submatrixLinearMap m I j) :=
    fun y ↦ ⟨y.1 - z₀, hmem_range y.1 y.2⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective emb
    (fun _ _ h ↦ Subtype.ext (sub_left_injective (congrArg Subtype.val h)))

/-- **Theorem 24 (`\label{upperBound}`, `FFAK.tex:799-803`)**: For any `q`-LMUC `ℒ`, integer
`m ≥ 1`, achievable rate tuple `α ∈ ℛ_m(ℒ)`, subset `I ⊆ {1, …, n}`, and `j ∈ I`,
`∑_{i ∈ I} α_i ≤ rank(F_{I, j}) - rank(F_{I \ {j}, j}) + ∑_{k ∈ I \ {j}} s_k`. -/
theorem outerBound_sum_le {m : ℕ} (hm : 1 ≤ m) {α : Fin L.n → ℝ}
    (hα : α ∈ L.achievableRateRegionShot m) (I : Finset (Fin L.n))
    {j : Fin L.n} (hj : j ∈ I) :
    ∑ i ∈ I, α i ≤
      ((L.submatrixBlock I j).rank : ℝ) -
        ((L.submatrixBlock (I.erase j) j).rank : ℝ) +
          ∑ k ∈ I.erase j, (L.s k : ℝ) := by
  rw [L.mem_achievableRateRegionShot_iff] at hα
  rcases hα with ⟨C, hC, hne, hα_eq⟩
  choose c₀ hc₀ using fun i ↦ hne i
  let C' : L.ExternalCode m := fun i ↦ if i ∈ I then C i else {c₀ i}
  have hsub : ∀ i, C' i ⊆ C i := fun i ↦ by
    dsimp only [C']; split_ifs with hi
    · exact Finset.Subset.refl _
    · exact Finset.singleton_subset_iff.mpr (hc₀ i)
  have hC' : L.IsUnambiguous C' := hC.mono L hsub
  have hC'_compl : ∀ i ∉ I, (C' i).Nonempty := fun i hi ↦ by simp [C', hi]
  have hC'_single : ∀ i ∉ I, C' i = {c₀ i} := fun i hi ↦ by simp [C', hi]
  have hC'_eq : ∀ i ∈ I, C' i = C i := fun i hi ↦ by simp [C', hi]
  let kerCard := Fintype.card (LinearMap.ker (L.submatrixLinearMap m (I.erase j) j))
  have hclaim : ∀ x ∈ C' j,
      (∏ k ∈ I.erase j, (C' k).card) ≤ (L.fanOutWord C' j x).card * kerCard :=
    fun x _ ↦ L.prod_card_erase_le_card_fanOutWord_mul_card_ker m C' I hC'_compl j x
  have hsum_claim : (∏ k ∈ I, (C k).card) ≤ (L.fanOut C' j).card * kerCard := by
    have hprod_I : (∏ k ∈ I, (C k).card) = (C' j).card * ∏ k ∈ I.erase j, (C' k).card := by
      rw [← Finset.mul_prod_erase I (fun k ↦ (C k).card) hj, hC'_eq j hj]
      congr 1; exact Finset.prod_congr rfl fun k hk ↦ by rw [hC'_eq k (Finset.mem_of_mem_erase hk)]
    rw [hprod_I, hC'.card_fanOut_eq_sum L j, Finset.sum_mul]
    simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hclaim
  have hfan_le := L.card_fanOut_le_of_singleton_compl hm C' I c₀ hC'_single j
  have hker_eq : kerCard = (Fintype.card Fq ^ m) ^
      ((∑ k ∈ I.erase j, L.s k) - (L.submatrixBlock (I.erase j) j).rank) :=
    L.card_ker_submatrixLinearMap hm (I.erase j) j
  let N : ℕ := (L.submatrixBlock I j).rank +
    ((∑ k ∈ I.erase j, L.s k) - (L.submatrixBlock (I.erase j) j).rank)
  have hprod_le : (∏ k ∈ I, (C k).card) ≤ (Fintype.card Fq ^ m) ^ N :=
    calc (∏ k ∈ I, (C k).card)
        ≤ (L.fanOut C' j).card * kerCard := hsum_claim
      _ ≤ (Fintype.card Fq ^ m) ^ (L.submatrixBlock I j).rank * kerCard :=
          Nat.mul_le_mul_right _ hfan_le
      _ = (Fintype.card Fq ^ m) ^ N := by rw [hker_eq, ← pow_add]
  have hrank_le : (L.submatrixBlock (I.erase j) j).rank ≤ ∑ k ∈ I.erase j, L.s k := by
    simpa only [L.card_submatrixRow (I.erase j)] using
      Matrix.rank_le_card_height (L.submatrixBlock (I.erase j) j)
  have hN_cast : (N : ℝ) = ((L.submatrixBlock I j).rank : ℝ) -
      ((L.submatrixBlock (I.erase j) j).rank : ℝ) + ∑ k ∈ I.erase j, (L.s k : ℝ) := by
    dsimp only [N]; rw [Nat.cast_add, Nat.cast_sub hrank_le, Nat.cast_sum]; ring
  rw [← hN_cast]
  have hb : (1 : ℝ) < (Fintype.card Fq : ℝ) ^ m := one_lt_card_pow (Fq := Fq) hm
  have hprod_pos : (0 : ℝ) < ((∏ k ∈ I, (C k).card : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun k _ ↦ Finset.Nonempty.card_pos (hne k)
  have hpow_pos : (0 : ℝ) < (((Fintype.card Fq : ℝ) ^ m) ^ N) := pow_pos (zero_lt_one.trans hb) _
  have hlog_le := (Real.strictMonoOn_logb hb).monotoneOn
    (Set.mem_Ioi.mpr hprod_pos) (Set.mem_Ioi.mpr hpow_pos) (by exact_mod_cast hprod_le)
  have hlog_lhs : Real.logb ((Fintype.card Fq : ℝ) ^ m) ((∏ k ∈ I, (C k).card : ℕ) : ℝ) =
      ∑ i ∈ I, α i := by
    rw [Nat.cast_prod, Real.logb_prod _ _ fun k _ ↦
      Nat.cast_ne_zero.mpr (ne_of_gt (Finset.Nonempty.card_pos (hne k)))]
    exact Finset.sum_congr rfl fun i _ ↦ (hα_eq i).symm
  have hlog_rhs : Real.logb ((Fintype.card Fq : ℝ) ^ m)
      (((Fintype.card Fq : ℝ) ^ m) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  rwa [hlog_lhs, hlog_rhs] at hlog_le

/-- **Theorem 24 (`\label{upperBound}`, `FFAK.tex:803-805`)**: For every nonempty subset
`I ⊆ {1, …, n}`,
`∑_{i ∈ I} α_i ≤ min_{j ∈ I} {rank(F_{I, j}) - rank(F_{I \ {j}, j}) + ∑_{k ∈ I \ {j}} s_k}`. -/
theorem outerBound_sum_le_inf' {m : ℕ} (hm : 1 ≤ m) {α : Fin L.n → ℝ}
    (hα : α ∈ L.achievableRateRegionShot m) {I : Finset (Fin L.n)} (hI : I.Nonempty) :
    ∑ i ∈ I, α i ≤
      I.inf' hI (fun j ↦
        ((L.submatrixBlock I j).rank : ℝ) -
          ((L.submatrixBlock (I.erase j) j).rank : ℝ) +
            ∑ k ∈ I.erase j, (L.s k : ℝ)) :=
  (Finset.le_inf'_iff hI _).mpr fun _ hj ↦ L.outerBound_sum_le hm hα I hj

end LMUC

/-! ### 5. Examples 25 and 26 (`\label{eee1}`, `FFAK.tex:864-973`) -/

/-- In Example 25, `rank(F_{{1, 2}, 1}) = 2` (`FFAK.tex:910`). -/
theorem example25_rank_univ_zero {Fq : Type*} [Field Fq] :
    ((example25LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank = 2 := by
  have hle : ((example25LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width
      ((example25LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2))
  have hge : 2 ≤ ((example25LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let r : Fin 2 ↪ (example25LMUC Fq).SubmatrixRow Finset.univ :=
      ⟨fun a ↦ ⟨⟨0, a⟩, Finset.mem_univ _⟩,
        fun _ _ h ↦ Fin.ext (congrArg (fun p ↦ p.1.2.1) h)⟩
    let c : Fin 2 ↪ Fin ((example25LMUC Fq).t 0) :=
      ⟨fun b ↦ b, fun _ _ h ↦ h⟩
    refine ⟨r, c, ?_⟩
    have hsub :
        ((example25LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).submatrix r c = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  omega

/-- In Example 25, `rank(F_{{2}, 1}) = 1` (`FFAK.tex:910`). -/
theorem example25_rank_erase_zero {Fq : Type*} [Field Fq] :
    ((example25LMUC Fq).submatrixBlock (Finset.univ.erase (0 : Fin 2)) (0 : Fin 2)).rank = 1 := by
  let J : Finset (Fin (example25LMUC Fq).n) := Finset.univ.erase 0
  have hle : ((example25LMUC Fq).submatrixBlock J (0 : Fin 2)).rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    let Lmat : Matrix ((example25LMUC Fq).SubmatrixRow J) (Fin 1) Fq :=
      fun p _ ↦ if p.1.2.1 = 0 then 1 else 0
    let Rmat : Matrix (Fin 1) (Fin ((example25LMUC Fq).t 0)) Fq :=
      fun _ b ↦ if b.1 = 1 then 1 else 0
    refine ⟨Lmat, Rmat, ?_⟩
    ext ⟨⟨i, a⟩, hi⟩ b
    rw [LMUC.submatrixBlock_apply, ← LMUC.block_apply, Matrix.mul_apply, Fin.sum_univ_one]
    have hi1 : i = 1 := by
      fin_cases i
      · exact False.elim ((Finset.mem_erase.mp hi).1 rfl)
      · rfl
    subst hi1
    fin_cases a <;> fin_cases b <;> (simp [Lmat, Rmat]; rfl)
  have hmem : (1 : Fin (example25LMUC Fq).n) ∈ J :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.one_ne_zero, Finset.mem_univ _⟩
  have hge : 1 ≤ ((example25LMUC Fq).submatrixBlock J (0 : Fin 2)).rank :=
    one_le_rank_of_ne_zero (⟨⟨(1 : Fin 2), (0 : Fin 2)⟩, hmem⟩ :
      (example25LMUC Fq).SubmatrixRow J) 1 (one_ne_zero : (1 : Fq) ≠ 0)
  exact Nat.le_antisymm hle hge

/-- In Example 25, `rank(F_{{1, 2}, 2}) = 2` (`FFAK.tex:912`). -/
theorem example25_rank_univ_one {Fq : Type*} [Field Fq] :
    ((example25LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank = 2 := by
  have hle : ((example25LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width
      ((example25LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2))
  have hge : 2 ≤ ((example25LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let r : Fin 2 ↪ (example25LMUC Fq).SubmatrixRow Finset.univ :=
      ⟨fun a ↦ ⟨⟨1, a⟩, Finset.mem_univ _⟩,
        fun _ _ h ↦ Fin.ext (congrArg (fun p ↦ p.1.2.1) h)⟩
    let c : Fin 2 ↪ Fin ((example25LMUC Fq).t 1) :=
      ⟨fun b ↦ b, fun _ _ h ↦ h⟩
    refine ⟨r, c, ?_⟩
    have hsub :
        ((example25LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).submatrix r c = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  omega

/-- In Example 25, `rank(F_{{1}, 2}) = 1` (`FFAK.tex:912`). -/
theorem example25_rank_erase_one {Fq : Type*} [Field Fq] :
    ((example25LMUC Fq).submatrixBlock (Finset.univ.erase (1 : Fin 2)) (1 : Fin 2)).rank = 1 := by
  let J : Finset (Fin (example25LMUC Fq).n) := Finset.univ.erase 1
  have hle : ((example25LMUC Fq).submatrixBlock J (1 : Fin 2)).rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    let Lmat : Matrix ((example25LMUC Fq).SubmatrixRow J) (Fin 1) Fq :=
      fun p _ ↦ if p.1.2.1 = 1 then 1 else 0
    let Rmat : Matrix (Fin 1) (Fin ((example25LMUC Fq).t 1)) Fq :=
      fun _ b ↦ if b.1 = 0 then 1 else 0
    refine ⟨Lmat, Rmat, ?_⟩
    ext ⟨⟨i, a⟩, hi⟩ b
    rw [LMUC.submatrixBlock_apply, ← LMUC.block_apply, Matrix.mul_apply, Fin.sum_univ_one]
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact False.elim ((Finset.mem_erase.mp hi).1 rfl)
    subst hi0
    fin_cases a <;> fin_cases b <;> (simp [Lmat, Rmat]; rfl)
  have hmem : (0 : Fin (example25LMUC Fq).n) ∈ J :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.zero_ne_one, Finset.mem_univ _⟩
  have hge : 1 ≤ ((example25LMUC Fq).submatrixBlock J (1 : Fin 2)).rank :=
    one_le_rank_of_ne_zero (⟨⟨(0 : Fin 2), (1 : Fin 2)⟩, hmem⟩ :
      (example25LMUC Fq).SubmatrixRow J) 0 (one_ne_zero : (1 : Fq) ≠ 0)
  exact Nat.le_antisymm hle hge

/-- **Example 25 (`\label{eee1}`, `FFAK.tex:908-915`)**: Both `j = 1` and `j = 2` evaluations of
Theorem 24 on `example25LMUC Fq` with `I = {1, 2}` equal `2 - 1 + 2 = 3`. -/
theorem example25_outerBound_bounds_eq_three {Fq : Type*} [Field Fq] :
    (((example25LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank : ℝ) -
        (((example25LMUC Fq).submatrixBlock
          (Finset.univ.erase (0 : Fin 2)) (0 : Fin 2)).rank : ℝ) +
          ∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, ((example25LMUC Fq).s k : ℝ) = 3 ∧
    (((example25LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank : ℝ) -
        (((example25LMUC Fq).submatrixBlock
          (Finset.univ.erase (1 : Fin 2)) (1 : Fin 2)).rank : ℝ) +
          ∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 1, ((example25LMUC Fq).s k : ℝ) = 3 := by
  have hs0 :
      (∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, ((example25LMUC Fq).s k : ℝ)) = 2 := by
    have he : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    rw [he, Finset.sum_singleton]; rfl
  have hs1 :
      (∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 1, ((example25LMUC Fq).s k : ℝ)) = 2 := by
    have he : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
    rw [he, Finset.sum_singleton]; rfl
  rw [example25_rank_univ_zero, example25_rank_erase_zero, example25_rank_univ_one,
    example25_rank_erase_one, hs0, hs1]
  constructor <;> norm_num

/-- **Example 25 (`\label{eee1}`, `FFAK.tex:908-915`)**: By Theorem 24 applied to `example25LMUC Fq`
with `I = {1, 2}`, for every `m ≥ 1` and `(α₁, α₂) ∈ ℛ_m(ℒ)` we have `α₁ + α₂ ≤ 3`. -/
theorem example25_outerBound {Fq : Type*} [Field Fq] [Fintype Fq]
    {m : ℕ} (hm : 1 ≤ m) {α : Fin (example25LMUC Fq).n → ℝ}
    (hα : α ∈ (example25LMUC Fq).achievableRateRegionShot m) :
    α 0 + α 1 ≤ 3 := by
  have h := (example25LMUC Fq).outerBound_sum_le hm hα Finset.univ (Finset.mem_univ (0 : Fin 2))
  rw [Fin.sum_univ_two, (example25_outerBound_bounds_eq_three (Fq := Fq)).1] at h
  exact h

/-- Linear embedding `c ↦ ![0, c]` of `Fq` as the subspace `⟨(0, 1)⟩ ⊆ Fq^2` in Example 25. -/
def example25Span01Emb (Fq : Type*) [Zero Fq] : Fq ↪ (Fin 2 → Fq) where
  toFun c := ![0, c]
  inj' _ _ h := congrFun h 1

/-- Linear embedding `c ↦ ![c, 0]` of `Fq` as the subspace `⟨(1, 0)⟩ ⊆ Fq^2` in Example 25. -/
def example25Span10Emb (Fq : Type*) [Zero Fq] : Fq ↪ (Fin 2 → Fq) where
  toFun c := ![c, 0]
  inj' _ _ h := congrFun h 0

/-- **Example 25 (`FFAK.tex:917`)**: The `1`-code `C = (𝔽_q^2, ⟨(0, 1)⟩)` for `example25LMUC Fq`. -/
def example25CodeTwoOne (Fq : Type*) [Field Fq] [Fintype Fq] :
    (example25LMUC Fq).CodeOver Fq :=
  fun i ↦ if i = 0 then Finset.univ else (Finset.univ : Finset Fq).map (example25Span01Emb Fq)

/-- **Example 25 (`FFAK.tex:917`)**: The `1`-code `C' = (⟨(1, 0)⟩, 𝔽_q^2)` for
`example25LMUC Fq`. -/
def example25CodeOneTwo (Fq : Type*) [Field Fq] [Fintype Fq] :
    (example25LMUC Fq).CodeOver Fq :=
  fun i ↦ if i = 0 then (Finset.univ : Finset Fq).map (example25Span10Emb Fq) else Finset.univ

/-- Explicit coordinate formulas for `(example25LMUC Fq).channelOutput`. -/
theorem example25_channelOutput_eq {Fq : Type*} [CommRing Fq]
    (c : ∀ j : Fin (example25LMUC Fq).n, Fin ((example25LMUC Fq).s j) → Fq) :
    (example25LMUC Fq).channelOutput c 0 0 = c 0 0 ∧
    (example25LMUC Fq).channelOutput c 0 1 = c 0 1 + c 1 0 ∧
    (example25LMUC Fq).channelOutput c 1 0 = c 0 1 + c 1 0 ∧
    (example25LMUC Fq).channelOutput c 1 1 = c 1 1 := by
  simp only [LMUC.channelOutput_eq_sum, Fin.sum_univ_two, Pi.add_apply, LMUC.actMatrix_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : Fq) • c 0 0 + (0 : Fq) • c 0 1 + ((0 : Fq) • c 1 0 + (0 : Fq) • c 1 1) = c 0 0
    simp
  · change (0 : Fq) • c 0 0 + (1 : Fq) • c 0 1 +
      ((1 : Fq) • c 1 0 + (0 : Fq) • c 1 1) = c 0 1 + c 1 0; simp
  · change (0 : Fq) • c 0 0 + (1 : Fq) • c 0 1 +
      ((1 : Fq) • c 1 0 + (0 : Fq) • c 1 1) = c 0 1 + c 1 0; simp
  · change (0 : Fq) • c 0 0 + (0 : Fq) • c 0 1 + ((0 : Fq) • c 1 0 + (1 : Fq) • c 1 1) = c 1 1
    simp

/-- The `1`-code `C = (𝔽_q^2, ⟨(0, 1)⟩)` is unambiguous for `example25LMUC Fq`. -/
theorem example25CodeTwoOne_isUnambiguous {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    (example25LMUC Fq).IsUnambiguous (example25CodeTwoOne Fq) := by
  rw [(example25LMUC Fq).isUnambiguous_iff]
  intro i x₁ x₂ hx₁ hx₂ hne
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rcases (LMUC.mem_fanOutWord_iff _ _ _ _ _).mp hy₁ with ⟨c₁, rfl, hc₁j, rfl⟩
  rcases (LMUC.mem_fanOutWord_iff _ _ _ _ _).mp hy₂ with ⟨c₂, rfl, hc₂j, hy⟩
  apply hne
  have h1 := example25_channelOutput_eq c₁
  have h2 := example25_channelOutput_eq c₂
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i <;> dsimp only at hx₁ hx₂ hc₁j hc₂j hy hne ⊢
  · rcases Finset.mem_map.mp (hc₁j 1 h10) with ⟨u₁, _, hu₁⟩
    rcases Finset.mem_map.mp (hc₂j 1 h10) with ⟨u₂, _, hu₂⟩
    have hu₁0 : c₁ 1 0 = 0 := (congrFun hu₁ 0).symm
    have hu₂0 : c₂ 1 0 = 0 := (congrFun hu₂ 0).symm
    ext b; fin_cases b
    · have hb0 : (example25LMUC Fq).channelOutput c₂ 0 0 =
        (example25LMUC Fq).channelOutput c₁ 0 0 := congrFun hy 0
      rw [h1.1, h2.1] at hb0; exact hb0.symm
    · have hb1 : (example25LMUC Fq).channelOutput c₂ 0 1 =
        (example25LMUC Fq).channelOutput c₁ 0 1 := congrFun hy 1
      rw [h1.2.1, h2.2.1, hu₁0, hu₂0, add_zero, add_zero] at hb1; exact hb1.symm
  · rcases Finset.mem_map.mp hx₁ with ⟨u₁, _, hu₁⟩
    rcases Finset.mem_map.mp hx₂ with ⟨u₂, _, hu₂⟩
    have hb1 : (example25LMUC Fq).channelOutput c₂ 1 1 =
      (example25LMUC Fq).channelOutput c₁ 1 1 := congrFun hy 1
    have hu₁_1 : c₁ 1 1 = u₁ := (congrFun hu₁ 1).symm
    have hu₂_1 : c₂ 1 1 = u₂ := (congrFun hu₂ 1).symm
    rw [h1.2.2.2, h2.2.2.2, hu₁_1, hu₂_1] at hb1
    rw [← hu₁, ← hu₂, hb1]

/-- The `1`-code `C' = (⟨(1, 0)⟩, 𝔽_q^2)` is unambiguous for `example25LMUC Fq`. -/
theorem example25CodeOneTwo_isUnambiguous {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    (example25LMUC Fq).IsUnambiguous (example25CodeOneTwo Fq) := by
  rw [(example25LMUC Fq).isUnambiguous_iff]
  intro i x₁ x₂ hx₁ hx₂ hne
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rcases (LMUC.mem_fanOutWord_iff _ _ _ _ _).mp hy₁ with ⟨c₁, rfl, hc₁j, rfl⟩
  rcases (LMUC.mem_fanOutWord_iff _ _ _ _ _).mp hy₂ with ⟨c₂, rfl, hc₂j, hy⟩
  apply hne
  have h1 := example25_channelOutput_eq c₁
  have h2 := example25_channelOutput_eq c₂
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases i <;> dsimp only at hx₁ hx₂ hc₁j hc₂j hy hne ⊢
  · rcases Finset.mem_map.mp hx₁ with ⟨u₁, _, hu₁⟩
    rcases Finset.mem_map.mp hx₂ with ⟨u₂, _, hu₂⟩
    have hb0 : (example25LMUC Fq).channelOutput c₂ 0 0 =
      (example25LMUC Fq).channelOutput c₁ 0 0 := congrFun hy 0
    have hu₁_0 : c₁ 0 0 = u₁ := (congrFun hu₁ 0).symm
    have hu₂_0 : c₂ 0 0 = u₂ := (congrFun hu₂ 0).symm
    rw [h1.1, h2.1, hu₁_0, hu₂_0] at hb0
    rw [← hu₁, ← hu₂, hb0]
  · rcases Finset.mem_map.mp (hc₁j 0 h01) with ⟨u₁, _, hu₁⟩
    rcases Finset.mem_map.mp (hc₂j 0 h01) with ⟨u₂, _, hu₂⟩
    have hu₁1 : c₁ 0 1 = 0 := (congrFun hu₁ 1).symm
    have hu₂1 : c₂ 0 1 = 0 := (congrFun hu₂ 1).symm
    ext b; fin_cases b
    · have hb0 : (example25LMUC Fq).channelOutput c₂ 1 0 =
        (example25LMUC Fq).channelOutput c₁ 1 0 := congrFun hy 0
      rw [h1.2.2.1, h2.2.2.1, hu₁1, hu₂1, zero_add, zero_add] at hb0; exact hb0.symm
    · have hb1 : (example25LMUC Fq).channelOutput c₂ 1 1 =
        (example25LMUC Fq).channelOutput c₁ 1 1 := congrFun hy 1
      rw [h1.2.2.2, h2.2.2.2] at hb1; exact hb1.symm

/-- **Example 25 (`FFAK.tex:917`)**: The rate `(2, 1)` is achievable in one shot for
`example25LMUC Fq`. -/
theorem example25_rate_two_one_mem {Fq : Type*} [Field Fq] [Fintype Fq] :
    (![(2 : ℝ), 1] : Fin (example25LMUC Fq).n → ℝ) ∈
      (example25LMUC Fq).achievableRateRegionShot 1 := by
  classical
  rw [(example25LMUC Fq).mem_achievableRateRegionShot_one_iff]
  refine ⟨example25CodeTwoOne Fq, example25CodeTwoOne_isUnambiguous, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Finset.univ_nonempty
    · simp [example25CodeTwoOne, Finset.univ_nonempty]
  · intro i
    have hq : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
    fin_cases i
    · change (2 : ℝ) = Real.logb (Fintype.card Fq : ℝ) ((example25CodeTwoOne Fq 0).card : ℝ)
      have hc0 : (example25CodeTwoOne Fq 0).card = Fintype.card Fq ^ 2 := by
        simp [example25CodeTwoOne]
      rw [hc0, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq]; ring
    · change (1 : ℝ) = Real.logb (Fintype.card Fq : ℝ) ((example25CodeTwoOne Fq 1).card : ℝ)
      have hc1 : (example25CodeTwoOne Fq 1).card = Fintype.card Fq := by simp [example25CodeTwoOne]
      rw [hc1, Real.logb_self_eq_one hq]

/-- **Example 25 (`FFAK.tex:917`)**: The rate `(1, 2)` is achievable in one shot for
`example25LMUC Fq`. -/
theorem example25_rate_one_two_mem {Fq : Type*} [Field Fq] [Fintype Fq] :
    (![(1 : ℝ), 2] : Fin (example25LMUC Fq).n → ℝ) ∈
      (example25LMUC Fq).achievableRateRegionShot 1 := by
  classical
  rw [(example25LMUC Fq).mem_achievableRateRegionShot_one_iff]
  refine ⟨example25CodeOneTwo Fq, example25CodeOneTwo_isUnambiguous, ?_, ?_⟩
  · intro i; fin_cases i
    · simp [example25CodeOneTwo, Finset.univ_nonempty]
    · exact Finset.univ_nonempty
  · intro i
    have hq : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
    fin_cases i
    · change (1 : ℝ) = Real.logb (Fintype.card Fq : ℝ) ((example25CodeOneTwo Fq 0).card : ℝ)
      have hc0 : (example25CodeOneTwo Fq 0).card = Fintype.card Fq := by simp [example25CodeOneTwo]
      rw [hc0, Real.logb_self_eq_one hq]
    · change (2 : ℝ) = Real.logb (Fintype.card Fq : ℝ) ((example25CodeOneTwo Fq 1).card : ℝ)
      have hc1 : (example25CodeOneTwo Fq 1).card = Fintype.card Fq ^ 2 := by
        simp [example25CodeOneTwo]
      rw [hc1, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq]; ring

/-- In Example 26, `rank(F_{{1, 2}, 1}) = 1` (`FFAK.tex:962`). -/
theorem example26_rank_univ_zero {Fq : Type*} [Field Fq] :
    ((example26LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank = 1 := by
  have hle : ((example26LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank ≤ 1 := by
    simpa using Matrix.rank_le_card_width
      ((example26LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2))
  have hge : 1 ≤ ((example26LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank :=
    one_le_rank_of_ne_zero (⟨⟨(0 : Fin 2), 0⟩, Finset.mem_univ _⟩ :
      (example26LMUC Fq).SubmatrixRow Finset.univ) 0 (one_ne_zero : (1 : Fq) ≠ 0)
  omega

/-- In Example 26, `rank(F_{{2}, 1}) = 1` (`FFAK.tex:962`). -/
theorem example26_rank_erase_zero {Fq : Type*} [Field Fq] :
    ((example26LMUC Fq).submatrixBlock (Finset.univ.erase (0 : Fin 2)) (0 : Fin 2)).rank = 1 := by
  let J : Finset (Fin (example26LMUC Fq).n) := Finset.univ.erase 0
  have hle : ((example26LMUC Fq).submatrixBlock J (0 : Fin 2)).rank ≤ 1 := by
    simpa using Matrix.rank_le_card_width ((example26LMUC Fq).submatrixBlock J (0 : Fin 2))
  have hmem : (1 : Fin (example26LMUC Fq).n) ∈ J :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.one_ne_zero, Finset.mem_univ _⟩
  have hge : 1 ≤ ((example26LMUC Fq).submatrixBlock J (0 : Fin 2)).rank :=
    one_le_rank_of_ne_zero (⟨⟨(1 : Fin 2), 0⟩, hmem⟩ :
      (example26LMUC Fq).SubmatrixRow J) 0 (one_ne_zero : (1 : Fq) ≠ 0)
  exact Nat.le_antisymm hle hge

/-- In Example 26, `rank(F_{{1, 2}, 2}) = 2` (`FFAK.tex:964`). -/
theorem example26_rank_univ_one {Fq : Type*} [Field Fq] :
    ((example26LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank = 2 := by
  have hle : ((example26LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width
      ((example26LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2))
  have hge : 2 ≤ ((example26LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let r : Fin 2 ↪ (example26LMUC Fq).SubmatrixRow Finset.univ :=
      ⟨fun a ↦ ⟨⟨1, a⟩, Finset.mem_univ _⟩,
        fun _ _ h ↦ Fin.ext (congrArg (fun p ↦ p.1.2.1) h)⟩
    let c : Fin 2 ↪ Fin ((example26LMUC Fq).t 1) :=
      ⟨fun b ↦ b, fun _ _ h ↦ h⟩
    refine ⟨r, c, ?_⟩
    have hsub :
        ((example26LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).submatrix r c = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  exact Nat.le_antisymm hle hge

/-- In Example 26, `rank(F_{{1}, 2}) = 1` (`FFAK.tex:964`). -/
theorem example26_rank_erase_one {Fq : Type*} [Field Fq] :
    ((example26LMUC Fq).submatrixBlock (Finset.univ.erase (1 : Fin 2)) (1 : Fin 2)).rank = 1 := by
  let J : Finset (Fin (example26LMUC Fq).n) := Finset.univ.erase 1
  have hle : ((example26LMUC Fq).submatrixBlock J (1 : Fin 2)).rank ≤ 1 := by
    have hcard : Fintype.card ((example26LMUC Fq).SubmatrixRow J) = 1 := by
      rw [LMUC.card_submatrixRow]
      dsimp only [J]
      have he : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
      rw [he, Finset.sum_singleton]; rfl
    simpa only [hcard] using Matrix.rank_le_card_height
      ((example26LMUC Fq).submatrixBlock J (1 : Fin 2))
  have hmem : (0 : Fin (example26LMUC Fq).n) ∈ J :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.zero_ne_one, Finset.mem_univ _⟩
  have h1 : ((example26LMUC Fq).submatrixBlock J (1 : Fin 2))
      (⟨⟨(0 : Fin 2), 0⟩, hmem⟩ : (example26LMUC Fq).SubmatrixRow J) 0 = (1 : Fq) := by
    rw [LMUC.submatrixBlock_apply, ← LMUC.block_apply]; rfl
  have hge : 1 ≤ ((example26LMUC Fq).submatrixBlock J (1 : Fin 2)).rank :=
    one_le_rank_of_ne_zero (⟨⟨(0 : Fin 2), 0⟩, hmem⟩ :
      (example26LMUC Fq).SubmatrixRow J) 0 (by rw [h1]; exact one_ne_zero)
  exact Nat.le_antisymm hle hge

/-- **Example 26 (`\label{eee2}`, `FFAK.tex:960-967`)**: Both `j = 1` and `j = 2` evaluations of
Theorem 24 on `example26LMUC Fq` with `I = {1, 2}` yield `1 - 1 + 2 = 2` and `2 - 1 + 1 = 2`. -/
theorem example26_outerBound_bounds_eq_two {Fq : Type*} [Field Fq] :
    (((example26LMUC Fq).submatrixBlock Finset.univ (0 : Fin 2)).rank : ℝ) -
        (((example26LMUC Fq).submatrixBlock
          (Finset.univ.erase (0 : Fin 2)) (0 : Fin 2)).rank : ℝ) +
          ∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, ((example26LMUC Fq).s k : ℝ) = 2 ∧
    (((example26LMUC Fq).submatrixBlock Finset.univ (1 : Fin 2)).rank : ℝ) -
        (((example26LMUC Fq).submatrixBlock
          (Finset.univ.erase (1 : Fin 2)) (1 : Fin 2)).rank : ℝ) +
          ∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 1, ((example26LMUC Fq).s k : ℝ) = 2 := by
  have hs0 :
      (∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 0, ((example26LMUC Fq).s k : ℝ)) = 2 := by
    have he : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have h1 : (example26LMUC Fq).s 1 = 2 := by simp
    rw [he, Finset.sum_singleton, h1]; norm_num
  have hs1 :
      (∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 1, ((example26LMUC Fq).s k : ℝ)) = 1 := by
    have he : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
    have h0 : (example26LMUC Fq).s 0 = 1 := by simp
    rw [he, Finset.sum_singleton, h0]; norm_num
  rw [example26_rank_univ_zero, example26_rank_erase_zero, example26_rank_univ_one,
    example26_rank_erase_one, hs0, hs1]
  constructor <;> norm_num

/-- **Example 26 (`\label{eee2}`, `FFAK.tex:958-967`)**: By Theorem 24 applied to `example26LMUC Fq`
with `I = {1, 2}`, for every `m ≥ 1` and `(α₁, α₂) ∈ ℛ_m(ℒ)` we have `α₁ + α₂ ≤ 2`. -/
theorem example26_outerBound {Fq : Type*} [Field Fq] [Fintype Fq]
    {m : ℕ} (hm : 1 ≤ m) {α : Fin (example26LMUC Fq).n → ℝ}
    (hα : α ∈ (example26LMUC Fq).achievableRateRegionShot m) :
    α 0 + α 1 ≤ 2 := by
  have h := (example26LMUC Fq).outerBound_sum_le hm hα Finset.univ (Finset.mem_univ (0 : Fin 2))
  rw [Fin.sum_univ_two, (example26_outerBound_bounds_eq_two (Fq := Fq)).1] at h
  exact h

end Papers.arxiv_2309_04431
