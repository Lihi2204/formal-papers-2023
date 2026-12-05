module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Gupta, Sugata Mandal, "Constant rank
   subspaces of alternating bilinear forms from Galois Theory", arXiv:2310.03340,
   https://arxiv.org/abs/2310.03340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03340.Transfer

import Mathlib.RingTheory.Norm.Basic

/-!
# Cyclic Eigenspace Decompositions and Degeneracy Criteria

This module formalizes the second half of Section 3 and the eigenspace direct-sum decomposition
used in Section 4b of Ashish Gupta and Sugata Mandal, *Constant rank subspaces of alternating
bilinear forms from Galois Theory* (`arXiv:2310.03340v1`).

## Main declarations

* `Papers.«arxiv-2310.03340».eigenspacePos`, `Papers.«arxiv-2310.03340».eigenspaceNeg`,
  `Papers.«arxiv-2310.03340».mem_eigenspacePos_iff`,
  `Papers.«arxiv-2310.03340».mem_eigenspaceNeg_iff`,
  `Papers.«arxiv-2310.03340».disjoint_eigenspacePos_eigenspaceNeg`,
  `Papers.«arxiv-2310.03340».eigenspacePos_two_mul_eq_sup`
* `Papers.«arxiv-2310.03340».finrank_eigenspaceNeg_div_pow_two`,
  `Papers.«arxiv-2310.03340».finrank_eigenspacePos_odd_part`,
  `Papers.«arxiv-2310.03340».finrank_eigenspaceNeg_odd_part`,
  `Papers.«arxiv-2310.03340».isInternal_eigenspace_decomp`,
  `Papers.«arxiv-2310.03340».isInternal_skewSubspace_eigenspace_decomp`
* `Papers.«arxiv-2310.03340».skewNormWitness`, `Papers.«arxiv-2310.03340».skewNormWitness_ne_zero`,
  `Papers.«arxiv-2310.03340».sq_apply_skewNormWitness`,
  `Papers.«arxiv-2310.03340».algebraMap_norm_fixedSubfield_two_of_mem_eigenspaceNeg`,
  `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_iff_of_mem_eigenspaceNeg`,
  `Papers.«arxiv-2310.03340».nondegenerate_skewForm_of_mem_eigenspaceNeg_half`,
  `Papers.«arxiv-2310.03340».isConstRankSubspace_map_skewFormMap_eigenspaceNeg_half`,
  `Papers.«arxiv-2310.03340».finrank_map_skewFormMap_eigenspaceNeg_half`
* `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_of_mem_eigenspacePos`,
  `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_of_mem_eigenspaceNeg`,
  `Papers.«arxiv-2310.03340».bilinRank_skewForm_of_mem_eigenspacePos`,
  `Papers.«arxiv-2310.03340».bilinRank_skewForm_of_mem_eigenspaceNeg`,
  `Papers.«arxiv-2310.03340».isConstRankSubspace_map_skewFormMap_eigenspacePos`,
  `Papers.«arxiv-2310.03340».isConstRankSubspace_map_skewFormMap_eigenspaceNeg`,
  `Papers.«arxiv-2310.03340».finrank_map_skewFormMap_eigenspacePos`,
  `Papers.«arxiv-2310.03340».finrank_map_skewFormMap_eigenspaceNeg`

## Source correspondence

* Section 3 (`\label{Egnspcdecomp}`) and Section 4b (`\eqref{A1decom}`):
  `eigenspacePos`, `eigenspaceNeg`, `finrank_eigenspaceNeg_div_pow_two`,
  `finrank_eigenspacePos_odd_part`, `finrank_eigenspaceNeg_odd_part`,
  `isInternal_eigenspace_decomp`, `isInternal_skewSubspace_eigenspace_decomp`.
* Section 3 (`\label{ degeneracy for E_i}`):
  `skewNormWitness`, `skewNormWitness_ne_zero`, `sq_apply_skewNormWitness`,
  `algebraMap_norm_fixedSubfield_two_of_mem_eigenspaceNeg`,
  `not_nondegenerate_skewForm_iff_of_mem_eigenspaceNeg`,
  `nondegenerate_skewForm_of_mem_eigenspaceNeg_half`,
  `isConstRankSubspace_map_skewFormMap_eigenspaceNeg_half`,
  `finrank_map_skewFormMap_eigenspaceNeg_half`.
* Section 3 (`\label{degeneracy for V1 ,V2}`):
  `not_nondegenerate_skewForm_of_mem_eigenspacePos`,
  `not_nondegenerate_skewForm_of_mem_eigenspaceNeg`,
  `bilinRank_skewForm_of_mem_eigenspacePos`,
  `bilinRank_skewForm_of_mem_eigenspaceNeg`,
  `isConstRankSubspace_map_skewFormMap_eigenspacePos`,
  `isConstRankSubspace_map_skewFormMap_eigenspaceNeg`,
  `finrank_map_skewFormMap_eigenspacePos`,
  `finrank_map_skewFormMap_eigenspaceNeg`.

-/

public section

namespace Papers.arxiv_2310_03340

/-! ### 1. Positive and Negative Eigenspaces of Cyclic Powers -/

section Eigenspaces

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The `+1`-eigenspace $L_m = \{b \in L \mid \sigma^m(b) = b\}$ viewed as a `K`-subspace of `L`. -/
@[expose] noncomputable def eigenspacePos (σ : L ≃ₐ[K] L) (m : ℕ) : Submodule K L :=
  (fixedSubfield K L σ m).toSubalgebra.toSubmodule

/-- Definitional unfolding of `eigenspacePos`. -/
theorem eigenspacePos_def (σ : L ≃ₐ[K] L) (m : ℕ) :
    eigenspacePos K L σ m = (fixedSubfield K L σ m).toSubalgebra.toSubmodule :=
  rfl

/-- The `-1`-eigenspace $\{b \in L \mid \sigma^m(b) = -b\}$ viewed as a `K`-subspace of `L`. -/
@[expose] noncomputable def eigenspaceNeg (σ : L ≃ₐ[K] L) (m : ℕ) : Submodule K L :=
  LinearMap.ker ((σ ^ m).toLinearMap + LinearMap.id)

/-- Definitional unfolding of `eigenspaceNeg`. -/
theorem eigenspaceNeg_def (σ : L ≃ₐ[K] L) (m : ℕ) :
    eigenspaceNeg K L σ m = LinearMap.ker ((σ ^ m).toLinearMap + LinearMap.id) :=
  rfl

variable {K L}

private lemma algEquiv_pow_comm (σ : L ≃ₐ[K] L) (m r : ℕ) (b : L) :
    (σ ^ m) ((σ ^ r) b) = (σ ^ r) ((σ ^ m) b) := by
  change ((σ ^ m) * (σ ^ r)) b = ((σ ^ r) * (σ ^ m)) b
  rw [← pow_add, ← pow_add, add_comm]

private lemma two_ne_zero_of_algebra (h2 : (2 : K) ≠ 0) : (2 : L) ≠ 0 := by
  have h2K : algebraMap K L (2 : K) ≠ 0 :=
    fun h ↦ h2 ((algebraMap K L).injective (h.trans (map_zero _).symm))
  simpa only [map_ofNat] using h2K

/-- Membership in `eigenspacePos K L σ m` holds if and only if $\sigma^m(b) = b$. -/
@[simp, grind =]
theorem mem_eigenspacePos_iff (σ : L ≃ₐ[K] L) (m : ℕ) (b : L) :
    b ∈ eigenspacePos K L σ m ↔ (σ ^ m) b = b :=
  mem_fixedSubfield_iff σ m b

/-- Membership in `eigenspaceNeg K L σ m` holds if and only if $\sigma^m(b) = -b$. -/
@[simp, grind =]
theorem mem_eigenspaceNeg_iff (σ : L ≃ₐ[K] L) (m : ℕ) (b : L) :
    b ∈ eigenspaceNeg K L σ m ↔ (σ ^ m) b = -b := by
  rw [eigenspaceNeg_def, LinearMap.mem_ker, LinearMap.add_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.id_apply, add_eq_zero_iff_eq_neg]

/-- `eigenspacePos K L σ m` is invariant under $\sigma$. -/
theorem apply_mem_eigenspacePos {σ : L ≃ₐ[K] L} {m : ℕ} {b : L}
    (hb : b ∈ eigenspacePos K L σ m) :
    σ b ∈ eigenspacePos K L σ m := by
  rw [mem_eigenspacePos_iff] at hb ⊢
  calc (σ ^ m) (σ b) = (σ ^ m) ((σ ^ 1) b) := by simp
    _ = (σ ^ 1) ((σ ^ m) b) := algEquiv_pow_comm σ m 1 b
    _ = σ b := by simp [hb]

/-- `eigenspaceNeg K L σ m` is invariant under $\sigma$. -/
theorem apply_mem_eigenspaceNeg {σ : L ≃ₐ[K] L} {m : ℕ} {b : L}
    (hb : b ∈ eigenspaceNeg K L σ m) :
    σ b ∈ eigenspaceNeg K L σ m := by
  rw [mem_eigenspaceNeg_iff] at hb ⊢
  calc (σ ^ m) (σ b) = (σ ^ m) ((σ ^ 1) b) := by simp
    _ = (σ ^ 1) ((σ ^ m) b) := algEquiv_pow_comm σ m 1 b
    _ = -σ b := by simp [hb]

/-- `eigenspacePos K L σ m` is invariant under every iterate $\sigma^r$. -/
theorem pow_apply_mem_eigenspacePos {σ : L ≃ₐ[K] L} {m : ℕ} (r : ℕ) {b : L}
    (hb : b ∈ eigenspacePos K L σ m) :
    (σ ^ r) b ∈ eigenspacePos K L σ m := by
  rw [mem_eigenspacePos_iff] at hb ⊢
  rw [algEquiv_pow_comm, hb]

/-- `eigenspaceNeg K L σ m` is invariant under every iterate $\sigma^r$. -/
theorem pow_apply_mem_eigenspaceNeg {σ : L ≃ₐ[K] L} {m : ℕ} (r : ℕ) {b : L}
    (hb : b ∈ eigenspaceNeg K L σ m) :
    (σ ^ r) b ∈ eigenspaceNeg K L σ m := by
  rw [mem_eigenspaceNeg_iff] at hb ⊢
  rw [algEquiv_pow_comm, hb, map_neg]

/-- `eigenspaceNeg K L σ m` is closed under scalar multiplication by `fixedSubfield K L σ m`. -/
theorem smul_mem_eigenspaceNeg (σ : L ≃ₐ[K] L) (m : ℕ) (a : fixedSubfield K L σ m) {b : L}
    (hb : b ∈ eigenspaceNeg K L σ m) :
    a • b ∈ eigenspaceNeg K L σ m := by
  rw [mem_eigenspaceNeg_iff] at hb ⊢
  have ha : (σ ^ m) (a : L) = (a : L) := (mem_fixedSubfield_iff σ m (a : L)).mp a.2
  change (σ ^ m) ((a : L) * b) = -((a : L) * b)
  rw [map_mul, ha, hb, mul_neg]

/-- `eigenspaceNeg K L σ m` is closed under multiplication by elements of
`fixedSubfield K L σ m`. -/
theorem mul_mem_eigenspaceNeg_of_mem_fixedSubfield {σ : L ≃ₐ[K] L} {m : ℕ} {a b : L}
    (ha : a ∈ fixedSubfield K L σ m) (hb : b ∈ eigenspaceNeg K L σ m) :
    a * b ∈ eigenspaceNeg K L σ m :=
  smul_mem_eigenspaceNeg σ m ⟨a, ha⟩ hb

/-- The square of any element of `eigenspaceNeg K L σ m` lies in `eigenspacePos K L σ m`. -/
theorem sq_mem_eigenspacePos_of_mem_eigenspaceNeg {σ : L ≃ₐ[K] L} {m : ℕ} {b : L}
    (hb : b ∈ eigenspaceNeg K L σ m) :
    b ^ 2 ∈ eigenspacePos K L σ m := by
  rw [mem_eigenspaceNeg_iff] at hb
  rw [mem_eigenspacePos_iff, map_pow, hb, neg_sq]

/-- `eigenspacePos K L σ m` embeds in `eigenspacePos K L σ (2 * m)`. -/
theorem eigenspacePos_le_two_mul (σ : L ≃ₐ[K] L) (m : ℕ) :
    eigenspacePos K L σ m ≤ eigenspacePos K L σ (2 * m) := by
  intro b hb
  rw [mem_eigenspacePos_iff] at hb ⊢
  rw [mul_comm, pow_mul]
  change (σ ^ m) ((σ ^ m) b) = b
  rw [hb, hb]

/-- `eigenspaceNeg K L σ m` embeds in `eigenspacePos K L σ (2 * m)`. -/
theorem eigenspaceNeg_le_pos_two_mul (σ : L ≃ₐ[K] L) (m : ℕ) :
    eigenspaceNeg K L σ m ≤ eigenspacePos K L σ (2 * m) := by
  intro b hb
  rw [mem_eigenspaceNeg_iff] at hb
  rw [mem_eigenspacePos_iff, mul_comm, pow_mul]
  change (σ ^ m) ((σ ^ m) b) = b
  rw [hb, map_neg, hb, neg_neg]

/-- When `char K ≠ 2`, `eigenspacePos K L σ m` and `eigenspaceNeg K L σ m` are disjoint. -/
theorem disjoint_eigenspacePos_eigenspaceNeg (h2 : (2 : K) ≠ 0) (σ : L ≃ₐ[K] L) (m : ℕ) :
    Disjoint (eigenspacePos K L σ m) (eigenspaceNeg K L σ m) := by
  rw [Submodule.disjoint_def]
  intro x hxPos hxNeg
  rw [mem_eigenspacePos_iff] at hxPos
  rw [mem_eigenspaceNeg_iff] at hxNeg
  have h2x : (2 : K) • x = 0 := by
    rw [two_smul]
    calc x + x = (σ ^ m) x + x := by rw [hxPos]
      _ = -x + x := by rw [hxNeg]
      _ = 0 := neg_add_cancel x
  exact (smul_eq_zero.mp h2x).resolve_left h2

/-- When `char K ≠ 2`, $L_{2m} = L_m \sqcup \{b \in L \mid \sigma^m(b) = -b\}$. -/
theorem eigenspacePos_two_mul_eq_sup (h2 : (2 : K) ≠ 0) (σ : L ≃ₐ[K] L) (m : ℕ) :
    eigenspacePos K L σ (2 * m) = eigenspacePos K L σ m ⊔ eigenspaceNeg K L σ m := by
  refine le_antisymm ?_ (sup_le (eigenspacePos_le_two_mul σ m) (eigenspaceNeg_le_pos_two_mul σ m))
  intro x hx
  rw [mem_eigenspacePos_iff, mul_comm, pow_mul] at hx
  have hsq : (σ ^ m) ((σ ^ m) x) = x := hx
  have h2L : (2 : L) ≠ 0 := two_ne_zero_of_algebra h2
  let p : L := (x + (σ ^ m) x) / 2
  let q : L := (x - (σ ^ m) x) / 2
  have hp : p ∈ eigenspacePos K L σ m := by
    rw [mem_eigenspacePos_iff]
    simp only [p, map_div₀, map_add, map_ofNat, hsq, add_comm]
  have hq : q ∈ eigenspaceNeg K L σ m := by
    rw [mem_eigenspaceNeg_iff]
    simp only [q, map_div₀, map_sub, map_ofNat, hsq]
    ring
  have hpq : p + q = x := by
    simp only [p, q]
    field_simp [h2L]
    ring
  rw [← hpq]
  exact Submodule.add_mem_sup hp hq

end Eigenspaces

/-! ### 2. Dimension Formulas and Internal Direct-Sum Decomposition -/

section NatHelpers

private lemma pow_two_pos (t : ℕ) : 0 < 2 ^ t := pow_pos two_pos t

private lemma four_le_pow_two_of_two_le {α : ℕ} (hα : 2 ≤ α) : 4 ≤ 2 ^ α := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ α := Nat.pow_le_pow_right two_pos hα

private lemma div_pow_two_eq_two_mul_succ {n α k i : ℕ} (hα : 1 ≤ α) (hn : n = 2 ^ α * k)
    (hi2 : i ≤ α - 1) :
    n / 2 ^ i = 2 * (n / 2 ^ (i + 1)) := by
  have hpow1 : 2 ^ α = 2 ^ i * (2 * 2 ^ (α - (i + 1))) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hpow2 : 2 ^ α = 2 ^ (i + 1) * 2 ^ (α - (i + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hn]
  conv_lhs => rw [hpow1, mul_assoc, Nat.mul_div_cancel_left _ (pow_two_pos i)]
  conv_rhs => rw [hpow2, mul_assoc, Nat.mul_div_cancel_left _ (pow_two_pos (i + 1))]
  ring

private lemma div_pow_two_succ_pos {n α k i : ℕ} (hα : 1 ≤ α) (hk : Odd k) (hn : n = 2 ^ α * k)
    (hi2 : i ≤ α - 1) :
    0 < n / 2 ^ (i + 1) := by
  have hpow : 2 ^ α = 2 ^ (i + 1) * 2 ^ (α - (i + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hn, hpow, mul_assoc, Nat.mul_div_cancel_left _ (pow_two_pos (i + 1))]
  exact Nat.mul_pos (pow_two_pos (α - (i + 1))) hk.pos

private lemma div_pow_two_sub_one_eq_mul {n α k i : ℕ} (hα : 2 ≤ α) (hn : n = 2 ^ α * k)
    (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) :
    n / 2 = 2 ^ (i - 1) * (n / 2 ^ i) := by
  have hpow1 : 2 ^ α = 2 * 2 ^ (α - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : 2 ^ α = 2 ^ i * 2 ^ (α - i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hpow3 : 2 ^ (α - 1) = 2 ^ (i - 1) * 2 ^ (α - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hn]
  conv_lhs => rw [hpow1, mul_assoc, Nat.mul_div_cancel_left _ two_pos, hpow3]
  conv_rhs => rw [hpow2, mul_assoc, Nat.mul_div_cancel_left _ (pow_two_pos i)]
  ring

private lemma div_pow_two_add_sum_eq {n α k t : ℕ} (hα : 1 ≤ α) (hn : n = 2 ^ α * k)
    (ht : t ≤ α - 1) :
    n / 2 ^ t + ∑ i ∈ Finset.Icc 1 t, n / 2 ^ i = n := by
  induction t with
  | zero => simp
  | succ t ih =>
      have ht_le : t ≤ α - 1 := Nat.le_of_succ_le ht
      have hdiv_eq := div_pow_two_eq_two_mul_succ hα hn ht_le
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have ih' := ih ht_le
      omega

end NatHelpers

section EigenspaceDecomp

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- When $\mathrm{Gal}(L / K) = \langle \sigma \rangle$ and $n = 2^\alpha k$ with $\alpha \ge 2$
and $k$ odd, we have $\sigma^2 \neq 1$. -/
theorem sq_ne_one_of_finrank_eq_pow_mul {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    σ ^ 2 ≠ 1 := by
  intro hsq
  have hord : orderOf σ = Module.finrank K L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hle2 : Module.finrank K L ≤ 2 := hord ▸ Nat.le_of_dvd two_pos hdvd
  have hk1 : 1 ≤ k := hk.pos
  have h4 : 4 ≤ 2 ^ α := four_le_pow_two_of_two_le hα
  have h4le : 4 ≤ Module.finrank K L := by
    rw [hn]
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ 2 ^ α * k := Nat.mul_le_mul h4 hk1
  omega

/-- For $1 \le i \le \alpha - 1$, $\dim_K(E_i) = n / 2^i$. -/
theorem finrank_eigenspaceNeg_div_pow_two (h2 : (2 : K) ≠ 0) {α k i : ℕ} (hα : 2 ≤ α)
    (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) :
    Module.finrank K (eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) =
      Module.finrank K L / 2 ^ i := by
  let n := Module.finrank K L
  let m := n / 2 ^ i
  have hm_eq : m = 2 ^ (α - i) * k := by
    have hpow : 2 ^ α = 2 ^ i * 2 ^ (α - i) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    dsimp [m, n]
    rw [hn, hpow, mul_assoc, Nat.mul_div_cancel_left _ (pow_two_pos i)]
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact Nat.mul_pos (pow_two_pos (α - i)) hk.pos
  have hm_dvd : m ∣ Module.finrank K L := by
    refine ⟨2 ^ i, ?_⟩
    have hpow : 2 ^ α = 2 ^ (α - i) * 2 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hn, hm_eq, hpow]
    ring
  have h2m_dvd : 2 * m ∣ Module.finrank K L := by
    refine ⟨2 ^ (i - 1), ?_⟩
    have hpow : 2 ^ α = 2 ^ (i - 1) * (2 * 2 ^ (α - i)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [hn, hm_eq, hpow]
    ring
  have hsup := eigenspacePos_two_mul_eq_sup h2 σ m
  have hdisj := disjoint_eigenspacePos_eigenspaceNeg h2 σ m
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (eigenspacePos K L σ m) (eigenspaceNeg K L σ m)
  rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at hdim
  have hdim_m : Module.finrank K (eigenspacePos K L σ m) = m :=
    finrank_fixedSubfield_of_dvd hσ hm_pos hm_dvd
  have hdim_2m : Module.finrank K (eigenspacePos K L σ (2 * m)) = 2 * m :=
    finrank_fixedSubfield_of_dvd hσ (by omega) h2m_dvd
  rw [hdim_2m, hdim_m] at hdim
  change Module.finrank K (eigenspaceNeg K L σ m) = m
  omega

/-- For $n = 2^\alpha k$ with $k$ odd, $\dim_K(V_1) = k$. -/
theorem finrank_eigenspacePos_odd_part {α k : ℕ} (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    Module.finrank K (eigenspacePos K L σ k) = k :=
  finrank_fixedSubfield_of_dvd hσ hk.pos (hn ▸ dvd_mul_left k (2 ^ α))

/-- When `char K ≠ 2` and $n = 2^\alpha k$ with $\alpha \ge 2$ and $k$ odd, $\dim_K(V_2) = k$. -/
theorem finrank_eigenspaceNeg_odd_part (h2 : (2 : K) ≠ 0) {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    Module.finrank K (eigenspaceNeg K L σ k) = k := by
  have hk_pos : 0 < k := hk.pos
  have hk_dvd : k ∣ Module.finrank K L := hn ▸ dvd_mul_left k (2 ^ α)
  have h2k_dvd : 2 * k ∣ Module.finrank K L := by
    refine ⟨2 ^ (α - 1), ?_⟩
    have hpow : 2 ^ α = 2 ^ (α - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hn, hpow]
    ring
  have hsup := eigenspacePos_two_mul_eq_sup h2 σ k
  have hdisj := disjoint_eigenspacePos_eigenspaceNeg h2 σ k
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (eigenspacePos K L σ k) (eigenspaceNeg K L σ k)
  rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at hdim
  have hdim_k : Module.finrank K (eigenspacePos K L σ k) = k :=
    finrank_fixedSubfield_of_dvd hσ hk_pos hk_dvd
  have hdim_2k : Module.finrank K (eigenspacePos K L σ (2 * k)) = 2 * k :=
    finrank_fixedSubfield_of_dvd hσ (by omega) h2k_dvd
  rw [hdim_2k, hdim_k] at hdim
  omega

private lemma eigenspacePos_finrank_eq_top (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    eigenspacePos K L σ (Module.finrank K L) = ⊤ := by
  have hord : orderOf σ = Module.finrank K L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  ext b
  simp only [mem_eigenspacePos_iff, Submodule.mem_top, ← hord, pow_orderOf_eq_one,
    AlgEquiv.one_apply]

private lemma iSup_eigenspaceNeg_prefix_eq_top (h2 : (2 : K) ≠ 0) {α k : ℕ} (hα : 2 ≤ α)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (t : ℕ) (ht : t ≤ α - 1) :
    eigenspacePos K L σ (Module.finrank K L / 2 ^ t) ⊔
        (⨆ i ∈ Finset.Icc 1 t, eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) =
      ⊤ := by
  induction t with
  | zero =>
      simp only [pow_zero, Nat.div_one, eigenspacePos_finrank_eq_top σ hσ]
      exact top_sup_eq _
  | succ t ih =>
      have ht_le : t ≤ α - 1 := Nat.le_of_succ_le ht
      have ih' := ih ht_le
      have hdiv_eq := div_pow_two_eq_two_mul_succ (by omega : 1 ≤ α) hn ht_le
      have hsplit : eigenspacePos K L σ (Module.finrank K L / 2 ^ t) =
          eigenspacePos K L σ (Module.finrank K L / 2 ^ (t + 1)) ⊔
            eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (t + 1)) := by
        rw [hdiv_eq]
        exact eigenspacePos_two_mul_eq_sup h2 σ _
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsup_ins :
          (⨆ i ∈ Finset.Icc 1 (t + 1), eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) =
            eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (t + 1)) ⊔
              (⨆ i ∈ Finset.Icc 1 t, eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) := by
        rw [hIcc]
        simp only [Finset.mem_insert, iSup_or]
        rw [iSup_sup_eq, iSup_iSup_eq_left]
      rw [hsup_ins, ← sup_assoc, ← hsplit]
      exact ih'

/-- **Eigenspace decomposition of `L`**: when `char K ≠ 2`, $L / K$ is cyclic of degree
$n = 2^\alpha k$ with $\alpha \ge 2$ and $k$ odd, and
$\mathrm{Gal}(L / K) = \langle \sigma \rangle$,
$L$ decomposes internally as $V_1 \oplus V_2 \oplus \bigoplus_{i=1}^{\alpha - 1} E_i$. -/
theorem isInternal_eigenspace_decomp (h2 : (2 : K) ≠ 0) {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    DirectSum.IsInternal
      (Sum.elim
        (fun b : Bool ↦ cond b (eigenspacePos K L σ k) (eigenspaceNeg K L σ k))
        (fun i : Finset.Icc 1 (α - 1) ↦
          eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ)))) := by
  let E := Sum.elim
    (fun b : Bool ↦ cond b (eigenspacePos K L σ k) (eigenspaceNeg K L σ k))
    (fun i : Finset.Icc 1 (α - 1) ↦
      eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ)))
  have hdiv_last : Module.finrank K L / 2 ^ (α - 1) = 2 * k := by
    have hpow : 2 ^ α = 2 ^ (α - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hn, hpow, mul_assoc, Nat.mul_div_cancel_left _ (pow_two_pos (α - 1))]
  have htop : (⨆ x, E x) = ⊤ := by
    have hpref := iSup_eigenspaceNeg_prefix_eq_top h2 hα hn hσ (α - 1) le_rfl
    rw [hdiv_last, eigenspacePos_two_mul_eq_sup h2 σ k] at hpref
    have hIcc :
        (⨆ i ∈ Finset.Icc 1 (α - 1), eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) =
          ⨆ i : Finset.Icc 1 (α - 1),
            eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ)) :=
      iSup_subtype'
        (f := fun i (_ : i ∈ Finset.Icc 1 (α - 1)) ↦
          eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i))
    have hsplit_sup : (⨆ x, E x) =
        eigenspacePos K L σ k ⊔ eigenspaceNeg K L σ k ⊔
          ⨆ i : Finset.Icc 1 (α - 1),
            eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ)) := by
      rw [iSup_sum, iSup_bool_eq]
      simp [E]
    rw [hsplit_sup, ← hIcc]
    exact hpref
  have : ∀ x, Module.Free K ↥(E x) := fun _ ↦ Module.Free.of_divisionRing K _
  have : ∀ x, Module.Finite K ↥(E x) := fun _ ↦ inferInstance
  have : FiniteDimensional K (DirectSum (Bool ⊕ Finset.Icc 1 (α - 1)) fun x ↦ ↥(E x)) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype K _ (fun x ↦ ↥(E x))).symm
  have hsum_fin :
      Module.finrank K (DirectSum (Bool ⊕ Finset.Icc 1 (α - 1)) fun x ↦ ↥(E x)) =
        Module.finrank K L := by
    rw [Module.finrank_directSum, Fintype.sum_sum_type, Fintype.sum_bool]
    have hV1 : Module.finrank K ↥(E (Sum.inl true)) = k :=
      finrank_eigenspacePos_odd_part hk hn hσ
    have hV2 : Module.finrank K ↥(E (Sum.inl false)) = k :=
      finrank_eigenspaceNeg_odd_part h2 hα hk hn hσ
    have hEi : (∑ i : Finset.Icc 1 (α - 1), Module.finrank K ↥(E (Sum.inr i))) =
        ∑ i ∈ Finset.Icc 1 (α - 1), Module.finrank K L / 2 ^ i := by
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (α - 1)) (fun i ↦ Module.finrank K L / 2 ^ i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := Finset.mem_Icc.mp i.2
      exact finrank_eigenspaceNeg_div_pow_two h2 hα hk hn hσ hi.1 hi.2
    rw [hV1, hV2, hEi]
    have htot := div_pow_two_add_sum_eq (by omega : 1 ≤ α) hn (t := α - 1) le_rfl
    rw [hdiv_last] at htot
    omega
  have hsurj : Function.Surjective (DirectSum.coeLinearMap E) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap]
    exact htop
  have hinj : Function.Injective (DirectSum.coeLinearMap E) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hsum_fin).mpr hsurj
  exact ⟨hinj, hsurj⟩

/-- Dimension of the image of a submodule under `skewFormMap K L σ` when $\sigma^2 \neq 1$. -/
theorem finrank_map_skewFormMap {σ : L ≃ₐ[K] L} (hsq : σ ^ 2 ≠ 1) (S : Submodule K L) :
    Module.finrank K (S.map (skewFormMap K L σ)) = Module.finrank K S := by
  have hinj : Function.Injective (skewFormMap K L σ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hsq b).mp hb
  exact (Submodule.equivMapOfInjective (skewFormMap K L σ) hinj S).symm.finrank_eq

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Dimension of a submodule of `altSubmodule K L K` pulled back to `skewSubspace K L σ` when it
lies inside `skewSubspace K L σ`. -/
theorem finrank_comap_skewSubspace {σ : L ≃ₐ[K] L}
    {W : Submodule K (LinearMap.BilinMap.altSubmodule K L K)} (hW : W ≤ skewSubspace K L σ) :
    Module.finrank K (W.comap (skewSubspace K L σ).subtype) = Module.finrank K W := by
  have hmap : (W.comap (skewSubspace K L σ).subtype).map (skewSubspace K L σ).subtype = W := by
    rw [Submodule.map_comap_subtype, inf_of_le_right hW]
  rw [← Submodule.finrank_map_subtype_eq (skewSubspace K L σ)
    (W.comap (skewSubspace K L σ).subtype), hmap]

/-- Transporting an internal direct-sum decomposition of `L` along `skewFormMap K L σ` into
`skewSubspace K L σ` when $\sigma^2 \neq 1$. -/
theorem isInternal_comap_map_skewFormMap {κ : Type*} [DecidableEq κ] {σ : L ≃ₐ[K] L}
    (hsq : σ ^ 2 ≠ 1) {A : κ → Submodule K L} (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal
      (fun j ↦ ((A j).map (skewFormMap K L σ)).comap (skewSubspace K L σ).subtype) := by
  let e : L ≃ₗ[K] skewSubspace K L σ := skewFormEquivOfSqNeOne K L σ hsq
  have hEq :
      (fun j ↦ ((A j).map (skewFormMap K L σ)).comap (skewSubspace K L σ).subtype) =
        fun j ↦ (A j).map e.toLinearMap := by
    funext j
    ext ⟨f, hf⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map, skewFormMap_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, Subtype.ext (coe_skewFormEquivOfSqNeOne_apply K L σ hsq b)⟩
    · rintro ⟨b, hb, hfb⟩
      exact ⟨b, hb,
        (coe_skewFormEquivOfSqNeOne_apply K L σ hsq b).symm.trans (congrArg Subtype.val hfb)⟩
  rw [hEq]
  let g : DirectSum κ (fun j ↦ ↥(A j)) ≃ₗ[K]
      DirectSum κ (fun j ↦ ↥((A j).map e.toLinearMap)) :=
    DirectSum.congrLinearEquiv fun j ↦ e.submoduleMap (A j)
  have hcomm : e.toLinearMap ∘ₗ DirectSum.coeLinearMap A =
      DirectSum.coeLinearMap (fun j ↦ (A j).map e.toLinearMap) ∘ₗ g.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro j
    ext x
    simp [g, DirectSum.congrLinearEquiv_toLinearMap]
  have hbij : Function.Bijective
      (DirectSum.coeLinearMap (fun j ↦ (A j).map e.toLinearMap) ∘ g) := by
    change Function.Bijective
      (DirectSum.coeLinearMap (fun j ↦ (A j).map e.toLinearMap) ∘ₗ g.toLinearMap)
    rw [← hcomm]
    exact e.bijective.comp hA
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ let ⟨z, hz⟩ := hbij.2 y; ⟨g z, hz⟩⟩
  have hxy' : DirectSum.coeLinearMap (fun j ↦ (A j).map e.toLinearMap) x =
      DirectSum.coeLinearMap (fun j ↦ (A j).map e.toLinearMap) y := hxy
  rw [← g.apply_symm_apply x, ← g.apply_symm_apply y] at hxy'
  exact g.symm.injective (hbij.1 hxy')

/-- **Eigenspace decomposition of $A^1$**: when `char K ≠ 2`, $L / K$ is cyclic of degree
$n = 2^\alpha k$ with $\alpha \ge 2$ and $k$ odd, and
$\mathrm{Gal}(L / K) = \langle \sigma \rangle$,
$A^1 = \mathrm{skewSubspace}\;K\;L\;\sigma$ decomposes internally as the images of $V_1$, $V_2$,
and $E_1, \dots, E_{\alpha - 1}$ under $b \mapsto f_{b,\sigma}$. -/
theorem isInternal_skewSubspace_eigenspace_decomp (h2 : (2 : K) ≠ 0) {α k : ℕ} (hα : 2 ≤ α)
    (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    DirectSum.IsInternal
      (Sum.elim
        (fun b : Bool ↦
          ((cond b (eigenspacePos K L σ k) (eigenspaceNeg K L σ k)).map
            (skewFormMap K L σ)).comap (skewSubspace K L σ).subtype)
        (fun i : Finset.Icc 1 (α - 1) ↦
          ((eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ))).map
            (skewFormMap K L σ)).comap (skewSubspace K L σ).subtype)) := by
  have hsq : σ ^ 2 ≠ 1 := sq_ne_one_of_finrank_eq_pow_mul hα hk hn hσ
  have hdec := isInternal_comap_map_skewFormMap hsq (isInternal_eigenspace_decomp h2 hα hk hn hσ)
  have hEq :
      (fun x : Bool ⊕ Finset.Icc 1 (α - 1) ↦
        ((Sum.elim
            (fun b : Bool ↦ cond b (eigenspacePos K L σ k) (eigenspaceNeg K L σ k))
            (fun i : Finset.Icc 1 (α - 1) ↦
              eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ))) x).map
          (skewFormMap K L σ)).comap (skewSubspace K L σ).subtype) =
      Sum.elim
        (fun b : Bool ↦
          ((cond b (eigenspacePos K L σ k) (eigenspaceNeg K L σ k)).map
            (skewFormMap K L σ)).comap (skewSubspace K L σ).subtype)
        (fun i : Finset.Icc 1 (α - 1) ↦
          ((eigenspaceNeg K L σ (Module.finrank K L / 2 ^ (i : ℕ))).map
            (skewFormMap K L σ)).comap (skewSubspace K L σ).subtype) := by
    ext x f
    cases x <;> rfl
  rw [← hEq]
  exact hdec

end EigenspaceDecomp

/-! ### 3. Degeneracy Criterion for `E_i` and Nondegeneracy on `E_1` -/

section DegeneracyEi

section Witness

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The partial even-power norm product
$w = \prod_{j=0}^{d-1} \sigma^{2j}(b)$ used to test degeneracy on $E_i$. -/
@[expose] noncomputable def skewNormWitness (σ : L ≃ₐ[K] L) (d : ℕ) (b : L) : L :=
  ∏ j ∈ Finset.range d, (σ ^ (2 * j)) b

/-- Definitional unfolding of `skewNormWitness`. -/
theorem skewNormWitness_def (σ : L ≃ₐ[K] L) (d : ℕ) (b : L) :
    skewNormWitness σ d b = ∏ j ∈ Finset.range d, (σ ^ (2 * j)) b :=
  rfl

/-- For `b ≠ 0`, `skewNormWitness σ d b ≠ 0`. -/
theorem skewNormWitness_ne_zero (σ : L ≃ₐ[K] L) (d : ℕ) {b : L} (hb : b ≠ 0) :
    skewNormWitness σ d b ≠ 0 := by
  rw [skewNormWitness_def, Finset.prod_ne_zero_iff]
  intro j _
  exact (σ ^ (2 * j)).map_ne_zero_iff.mpr hb

/-- Applying $\sigma$ commutes with forming `skewNormWitness`. -/
theorem skewNormWitness_apply (σ : L ≃ₐ[K] L) (d : ℕ) (b : L) :
    skewNormWitness σ d (σ b) = σ (skewNormWitness σ d b) := by
  simp only [skewNormWitness_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  calc (σ ^ (2 * j)) (σ b) = (σ ^ (2 * j)) ((σ ^ 1) b) := by simp
    _ = (σ ^ 1) ((σ ^ (2 * j)) b) := algEquiv_pow_comm σ (2 * j) 1 b
    _ = σ ((σ ^ (2 * j)) b) := by simp

/-- Doubling identity for `skewNormWitness`. -/
theorem skewNormWitness_two_mul (σ : L ≃ₐ[K] L) (d : ℕ) (b : L) :
    skewNormWitness σ (2 * d) b =
      skewNormWitness σ d b * (σ ^ (2 * d)) (skewNormWitness σ d b) := by
  conv_lhs => rw [skewNormWitness_def, two_mul, Finset.prod_range_add]
  congr 1
  simp only [skewNormWitness_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_add, pow_add, AlgEquiv.mul_apply]

/-- When $\sigma^{2d}(b) = b$, `skewNormWitness σ (2 * d) b = (skewNormWitness σ d b) ^ 2`. -/
theorem skewNormWitness_two_mul_of_mem_eigenspacePos {σ : L ≃ₐ[K] L} {d : ℕ} {b : L}
    (hb : b ∈ eigenspacePos K L σ (2 * d)) :
    skewNormWitness σ (2 * d) b = skewNormWitness σ d b ^ 2 := by
  rw [mem_eigenspacePos_iff] at hb
  rw [skewNormWitness_two_mul, sq]
  congr 1
  simp only [skewNormWitness_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [algEquiv_pow_comm, hb]

/-- When $\sigma^{2d}(b) = -b$, `skewNormWitness σ (2 * d) b = (-1)^d * (skewNormWitness σ d b)^2`.
-/
theorem skewNormWitness_two_mul_of_mem_eigenspaceNeg {σ : L ≃ₐ[K] L} {d : ℕ} {b : L}
    (hb : b ∈ eigenspaceNeg K L σ (2 * d)) :
    skewNormWitness σ (2 * d) b = (-1 : L) ^ d * skewNormWitness σ d b ^ 2 := by
  rw [mem_eigenspaceNeg_iff] at hb
  rw [skewNormWitness_two_mul]
  have hshift : (σ ^ (2 * d)) (skewNormWitness σ d b) =
      (-1 : L) ^ d * skewNormWitness σ d b := by
    simp only [skewNormWitness_def, map_prod]
    have hneg : ∀ j, (σ ^ (2 * d)) ((σ ^ (2 * j)) b) = -((σ ^ (2 * j)) b) := fun j ↦ by
      rw [algEquiv_pow_comm, hb, map_neg]
    simp_rw [hneg]
    rw [Finset.prod_neg, Finset.card_range]
  rw [hshift]
  ring

/-- When $\sigma^{2m}(b) = b$, `skewNormWitness σ (2^t * m) b = (skewNormWitness σ m b)^(2^t)`. -/
theorem skewNormWitness_pow_two_mul_of_mem_eigenspacePos {σ : L ≃ₐ[K] L} {m : ℕ} {b : L}
    (hb : b ∈ eigenspacePos K L σ (2 * m)) (t : ℕ) :
    skewNormWitness σ (2 ^ t * m) b = skewNormWitness σ m b ^ (2 ^ t) := by
  rw [mem_eigenspacePos_iff] at hb
  induction t with
  | zero => simp
  | succ t ih =>
      have hfix : b ∈ eigenspacePos K L σ (2 * (2 ^ t * m)) := by
        rw [mem_eigenspacePos_iff]
        have hmul : 2 * (2 ^ t * m) = (2 * m) * 2 ^ t := by ring
        rw [hmul, pow_mul]
        induction (2 ^ t) with
        | zero => simp
        | succ r ihr => rw [pow_succ', AlgEquiv.mul_apply, ihr, hb]
      have hexp : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [hexp, mul_assoc, skewNormWitness_two_mul_of_mem_eigenspacePos hfix, ih, ← pow_mul,
        mul_comm (2 ^ t) 2]

/-- For `d > 0` and $b$ with $\sigma^{2d}(b) = -b$, $\sigma^2(w) = -w$. -/
theorem sq_apply_skewNormWitness (σ : L ≃ₐ[K] L) {d : ℕ} (hd : 0 < d) {b : L}
    (hb : b ∈ eigenspaceNeg K L σ (2 * d)) :
    (σ ^ 2) (skewNormWitness σ d b) = -skewNormWitness σ d b := by
  rw [mem_eigenspaceNeg_iff] at hb
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [skewNormWitness_def, map_prod]
  have hshift : (∏ j ∈ Finset.range (d' + 1), (σ ^ 2) ((σ ^ (2 * j)) b)) =
      ∏ j ∈ Finset.range (d' + 1), (σ ^ (2 * (j + 1))) b := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← AlgEquiv.mul_apply, ← pow_add, mul_add, mul_one, add_comm]
  rw [hshift, Finset.prod_range_succ, hb, Finset.prod_range_succ']
  simp only [mul_zero, pow_zero, AlgEquiv.one_apply, mul_neg]

end Witness

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Norm formula on $E_i$: for $1 \le i \le \alpha - 1$ and $b \in E_i$,
$N_{L/L_2}(b) = (-1)^{n/4} w_i^{2^i}$ where
$w_i = \mathrm{skewNormWitness}\;\sigma\;(n / 2^{i + 1})\;b$. -/
theorem algebraMap_norm_fixedSubfield_two_of_mem_eigenspaceNeg {α k i : ℕ} (hα : 2 ≤ α)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) {b : L}
    (hb : b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) :
    (Algebra.norm (fixedSubfield K L σ 2) b : L) =
      (-1 : L) ^ (Module.finrank K L / 4) *
        skewNormWitness σ (Module.finrank K L / 2 ^ (i + 1)) b ^ (2 ^ i) := by
  have heven : Even (Module.finrank K L) := by
    have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hn, hpow, mul_assoc]
    exact even_two_mul _
  rw [algebraMap_norm_fixedSubfield_two_eq_prod hσ heven b]
  change skewNormWitness σ (Module.finrank K L / 2) b = _
  have h2m_eq := div_pow_two_eq_two_mul_succ (by omega : 1 ≤ α) hn hi2
  have hb_neg : b ∈ eigenspaceNeg K L σ (2 * (Module.finrank K L / 2 ^ (i + 1))) := by
    rwa [← h2m_eq]
  have hb_pos : b ∈ eigenspacePos K L σ (2 * (Module.finrank K L / 2 ^ i)) :=
    eigenspaceNeg_le_pos_two_mul σ _ hb
  have hstep1 : skewNormWitness σ (Module.finrank K L / 2) b =
      skewNormWitness σ (Module.finrank K L / 2 ^ i) b ^ (2 ^ (i - 1)) := by
    rw [div_pow_two_sub_one_eq_mul hα hn hi1 hi2]
    exact skewNormWitness_pow_two_mul_of_mem_eigenspacePos hb_pos (i - 1)
  have hstep2 : skewNormWitness σ (Module.finrank K L / 2 ^ i) b =
      (-1 : L) ^ (Module.finrank K L / 2 ^ (i + 1)) *
        skewNormWitness σ (Module.finrank K L / 2 ^ (i + 1)) b ^ 2 := by
    rw [h2m_eq]
    exact skewNormWitness_two_mul_of_mem_eigenspaceNeg hb_neg
  have hexp_w : 2 * 2 ^ (i - 1) = 2 ^ i := by
    rw [← pow_succ', Nat.sub_add_cancel hi1]
  have hexp_neg : (Module.finrank K L / 2 ^ (i + 1)) * 2 ^ (i - 1) = Module.finrank K L / 4 := by
    have hpow1 : 2 ^ α = 2 ^ (i + 1) * 2 ^ (α - (i + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow2 : 2 ^ α = 4 * 2 ^ (α - 2) := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4, ← pow_add, Nat.add_sub_of_le hα]
    have hpow3 : 2 ^ (α - (i + 1)) * 2 ^ (i - 1) = 2 ^ (α - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hn]
    conv_lhs => rw [hpow1, mul_assoc, Nat.mul_div_cancel_left _ (pow_two_pos (i + 1))]
    conv_rhs => rw [hpow2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
    calc (2 ^ (α - (i + 1)) * k) * 2 ^ (i - 1)
        = (2 ^ (α - (i + 1)) * 2 ^ (i - 1)) * k := by ring
      _ = 2 ^ (α - 2) * k := by rw [hpow3]
  rw [hstep1, hstep2, mul_pow, ← pow_mul, ← pow_mul, hexp_neg, hexp_w]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- For $1 \le i \le \alpha - 1$ and $b \in E_i \setminus \{0\}$, the ratio $\eta = \sigma(w)/w$
satisfies $\sigma(\eta) = -\eta^{-1}$. -/
theorem apply_div_skewNormWitness {α k i : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) (σ : L ≃ₐ[K] L) (hi2 : i ≤ α - 1) {b : L}
    (hb : b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) :
    let w := skewNormWitness σ (Module.finrank K L / 2 ^ (i + 1)) b
    σ (σ w / w) = -(σ w / w)⁻¹ := by
  intro w
  have hd_pos : 0 < Module.finrank K L / 2 ^ (i + 1) :=
    div_pow_two_succ_pos (by omega : 1 ≤ α) hk hn hi2
  have h2m_eq := div_pow_two_eq_two_mul_succ (by omega : 1 ≤ α) hn hi2
  have hb_neg : b ∈ eigenspaceNeg K L σ (2 * (Module.finrank K L / 2 ^ (i + 1))) := by
    rwa [← h2m_eq]
  have hsq_w : (σ ^ 2) w = -w := sq_apply_skewNormWitness σ hd_pos hb_neg
  calc σ (σ w / w) = σ (σ w) / σ w := map_div₀ σ (σ w) w
    _ = (σ ^ 2) w / σ w := by simp [sq, AlgEquiv.mul_apply]
    _ = (-w) / σ w := by rw [hsq_w]
    _ = -(σ w / w)⁻¹ := by rw [neg_div, inv_div]

/-- For $1 \le i \le \alpha - 1$ and $b \in E_i \setminus \{0\}$, $f_{b,\sigma}$ is degenerate if
and only if $\eta^{2^i} = 1$, where $\eta = \sigma(w)/w$. -/
theorem not_nondegenerate_skewForm_iff_pow_eq_one_of_mem_eigenspaceNeg {α k i : ℕ} (hα : 2 ≤ α)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) {b : L}
    (hb_mem : b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) (hb : b ≠ 0) :
    let w := skewNormWitness σ (Module.finrank K L / 2 ^ (i + 1)) b
    ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate ↔ (σ w / w) ^ (2 ^ i) = 1 := by
  intro w
  rw [not_nondegenerate_skewForm_iff_norm_div_eq_one σ hb]
  rw [← (algebraMap (fixedSubfield K L σ 2) L).injective.eq_iff, map_one]
  change (Algebra.norm (fixedSubfield K L σ 2) (σ b / b) : L) = 1 ↔ _
  have hnorm_div : (Algebra.norm (fixedSubfield K L σ 2) (σ b / b) : L) =
      (Algebra.norm (fixedSubfield K L σ 2) (σ b) : L) /
        (Algebra.norm (fixedSubfield K L σ 2) b : L) := by
    change algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) (σ b / b)) =
      algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) (σ b)) /
        algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) b)
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, map_mul, map_inv₀, ← div_eq_mul_inv]
  have hb_σ : σ b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i) :=
    apply_mem_eigenspaceNeg hb_mem
  have hnorm_b := algebraMap_norm_fixedSubfield_two_of_mem_eigenspaceNeg hα hn hσ hi1 hi2 hb_mem
  have hnorm_σb := algebraMap_norm_fixedSubfield_two_of_mem_eigenspaceNeg hα hn hσ hi1 hi2 hb_σ
  have hw_σ : skewNormWitness σ (Module.finrank K L / 2 ^ (i + 1)) (σ b) = σ w :=
    skewNormWitness_apply σ _ b
  have hsign : (-1 : L) ^ (Module.finrank K L / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hnorm_div, hnorm_σb, hnorm_b, hw_σ, mul_div_mul_left _ _ hsign, ← div_pow]

/-- **Degeneracy criterion for `E_i`**: for $1 \le i \le \alpha - 1$ and
$b \in E_i \setminus \{0\}$, $f_{b,\sigma}$ is degenerate if and only if $\eta = \sigma(w)/w$ is a
$2^i$-th root of unity in $L$ satisfying $\sigma(\eta) = -\eta^{-1}$. -/
theorem not_nondegenerate_skewForm_iff_of_mem_eigenspaceNeg {α k i : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (hi1 : 1 ≤ i) (hi2 : i ≤ α - 1) {b : L}
    (hb_mem : b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2 ^ i)) (hb : b ≠ 0) :
    let w := skewNormWitness σ (Module.finrank K L / 2 ^ (i + 1)) b
    let η := σ w / w
    ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate ↔
      η ^ (2 ^ i) = 1 ∧ σ η = -η⁻¹ := by
  intro w η
  have hη : σ η = -η⁻¹ := apply_div_skewNormWitness hα hk hn σ hi2 hb_mem
  exact (not_nondegenerate_skewForm_iff_pow_eq_one_of_mem_eigenspaceNeg hα hn hσ hi1 hi2 hb_mem
    hb).trans ⟨fun hpow ↦ ⟨hpow, hη⟩, fun h ↦ h.1⟩

/-- **Nondegeneracy on `E_1`**: when `char K ≠ 2`, $n = 2^\alpha k$ ($\alpha \ge 2$, $k$ odd),
and $\mathrm{Gal}(L / K) = \langle \sigma \rangle$, $f_{b,\sigma}$ is nondegenerate for every
$b \in E_1 \setminus \{0\}$. -/
theorem nondegenerate_skewForm_of_mem_eigenspaceNeg_half (h2 : (2 : K) ≠ 0) {α k : ℕ}
    (hα : 2 ≤ α) (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb_mem : b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2)) (hb : b ≠ 0) :
    (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate := by
  by_contra hdeg
  have hi2 : 1 ≤ α - 1 := by omega
  have hb1 : b ∈ eigenspaceNeg K L σ (Module.finrank K L / 2 ^ 1) := by simpa using hb_mem
  obtain ⟨hpow, hη⟩ :=
    (not_nondegenerate_skewForm_iff_of_mem_eigenspaceNeg hα hk hn hσ le_rfl hi2 hb1 hb).mp hdeg
  simp only [pow_one] at hpow
  let w := skewNormWitness σ (Module.finrank K L / 2 ^ (1 + 1)) b
  let η := σ w / w
  change η ^ 2 = 1 at hpow
  change σ η = -η⁻¹ at hη
  have h2L : (2 : L) ≠ 0 := two_ne_zero_of_algebra h2
  rcases sq_eq_one_iff.mp hpow with h1 | h1
  · have heq : (1 : L) = -1 := by simpa [h1] using hη
    apply h2L
    calc (2 : L) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 - (-1) := by rw [sub_neg_eq_add]
      _ = 0 := by rw [← heq, sub_self]
  · have heq : (-1 : L) = 1 := by simpa [h1] using hη
    apply h2L
    calc (2 : L) = 1 + 1 := one_add_one_eq_two.symm
      _ = (-1) + 1 := by rw [heq]
      _ = 0 := neg_add_cancel 1

/-- The image of $E_1$ under $b \mapsto f_{b,\sigma}$ is an $n$-subspace of alternating forms. -/
theorem isConstRankSubspace_map_skewFormMap_eigenspaceNeg_half (h2 : (2 : K) ≠ 0) {α k : ℕ}
    (hα : 2 ≤ α) (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    IsConstRankSubspace (Module.finrank K L)
      ((eigenspaceNeg K L σ (Module.finrank K L / 2)).map (skewFormMap K L σ)) := by
  rw [isConstRankSubspace_finrank_iff_nondegenerate]
  rintro f ⟨b, hb_mem, rfl⟩ hne
  have hb : b ≠ 0 := by
    rintro rfl
    apply hne
    rw [map_zero]
  exact nondegenerate_skewForm_of_mem_eigenspaceNeg_half h2 hα hk hn hσ hb_mem hb

/-- The image of $E_1$ under $b \mapsto f_{b,\sigma}$ has dimension $n / 2$. -/
theorem finrank_map_skewFormMap_eigenspaceNeg_half (h2 : (2 : K) ≠ 0) {α k : ℕ} (hα : 2 ≤ α)
    (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    Module.finrank K ((eigenspaceNeg K L σ (Module.finrank K L / 2)).map (skewFormMap K L σ)) =
      Module.finrank K L / 2 := by
  have hsq : σ ^ 2 ≠ 1 := sq_ne_one_of_finrank_eq_pow_mul hα hk hn hσ
  rw [finrank_map_skewFormMap hsq]
  simpa using finrank_eigenspaceNeg_div_pow_two h2 hα hk hn hσ le_rfl (by omega)

end DegeneracyEi

/-! ### 4. Degeneracy and Constant Rank `n - 2` on `V_1` and `V_2` -/

section DegeneracyV1V2

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma apply_pow_mod_of_apply_pow_eq {σ : L ≃ₐ[K] L} {k : ℕ} {c : L}
    (hc : (σ ^ k) c = c) (m : ℕ) :
    (σ ^ m) c = (σ ^ (m % k)) c := by
  have hq : ∀ q : ℕ, (σ ^ (k * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, hc, ih]
  conv_lhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, AlgEquiv.mul_apply, hq (m / k)]

private lemma prod_even_pow_eq_prod_pow_of_odd {σ : L ≃ₐ[K] L} {k : ℕ} (hk : Odd k) {c : L}
    (hc : (σ ^ k) c = c) :
    (∏ j ∈ Finset.range k, (σ ^ (2 * j)) c) = ∏ r ∈ Finset.range k, (σ ^ r) c := by
  have hcop : Nat.Coprime k 2 := hk.coprime_two_right
  have hinj : Set.InjOn (fun j ↦ (2 * j) % k) (Finset.range k) := by
    intro j₁ hj₁ j₂ hj₂ hmod
    rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ hmod.symm (le_of_not_ge hle)).symm
    have hdvd2 : k ∣ 2 * (j₂ - j₁) := by
      have hsub : 2 * j₂ - 2 * j₁ = 2 * (j₂ - j₁) := by omega
      rw [← hsub]
      exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
    have hdvd : k ∣ j₂ - j₁ := hcop.dvd_of_dvd_mul_left hdvd2
    have hz : j₂ - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hmem : ∀ j ∈ Finset.range k, (2 * j) % k ∈ Finset.range k := fun j _ ↦
    Finset.mem_range.mpr (Nat.mod_lt _ hk.pos)
  have hsurj : ∀ r ∈ Finset.range k, ∃ j, ∃ (_ : j ∈ Finset.range k), (2 * j) % k = r := by
    have himg : (Finset.range k).image (fun j ↦ (2 * j) % k) = Finset.range k := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        exact hmem j hj
      · rw [Finset.card_image_of_injOn hinj]
    intro r hr
    rw [← himg] at hr
    obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp hr
    exact ⟨j, hj, hjr⟩
  refine Finset.prod_bij (fun j _ ↦ (2 * j) % k) hmem hinj hsurj fun j _ ↦ ?_
  exact apply_pow_mod_of_apply_pow_eq hc (2 * j)

private lemma apply_prod_range_eq_self {σ : L ≃ₐ[K] L} {k : ℕ} (hk : 0 < k) {c : L}
    (hc : (σ ^ k) c = c) :
    σ (∏ r ∈ Finset.range k, (σ ^ r) c) = ∏ r ∈ Finset.range k, (σ ^ r) c := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [map_prod]
  have hshift : (∏ r ∈ Finset.range (k' + 1), σ ((σ ^ r) c)) =
      ∏ r ∈ Finset.range (k' + 1), (σ ^ (r + 1)) c := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← AlgEquiv.mul_apply, ← pow_succ']
  rw [hshift, Finset.prod_range_succ, hc, Finset.prod_range_succ']
  simp

variable [FiniteDimensional K L] [IsGalois K L]

private lemma algebraMap_norm_fixedSubfield_two_of_mem_pos_or_neg {α k : ℕ} (hα : 2 ≤ α)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb : b ∈ eigenspacePos K L σ k ∨ b ∈ eigenspaceNeg K L σ k) :
    (Algebra.norm (fixedSubfield K L σ 2) b : L) =
      (∏ j ∈ Finset.range k, (σ ^ (2 * j)) (b ^ 2)) ^ (2 ^ (α - 2)) := by
  have heven : Even (Module.finrank K L) := by
    have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hn, hpow, mul_assoc]
    exact even_two_mul _
  rw [algebraMap_norm_fixedSubfield_two_eq_prod hσ heven b]
  change skewNormWitness σ (Module.finrank K L / 2) b = _
  have h2k : b ∈ eigenspacePos K L σ (2 * k) := by
    rcases hb with hb | hb
    · exact eigenspacePos_le_two_mul σ k hb
    · exact eigenspaceNeg_le_pos_two_mul σ k hb
  have hdiv : Module.finrank K L / 2 = 2 ^ (α - 1) * k := by
    have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hn, hpow, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  rw [hdiv, skewNormWitness_pow_two_mul_of_mem_eigenspacePos h2k (α - 1)]
  have hpow : 2 ^ (α - 1) = 2 * 2 ^ (α - 2) := by
    rw [show α - 1 = (α - 2) + 1 from by omega, pow_succ']
  rw [hpow, pow_mul]
  congr 1
  rw [skewNormWitness_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (map_pow (σ ^ (2 * j)) b 2).symm

private lemma not_nondegenerate_skewForm_of_mem_pos_or_neg {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb : b ∈ eigenspacePos K L σ k ∨ b ∈ eigenspaceNeg K L σ k) :
    ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate := by
  rw [not_nondegenerate_skewForm_iff_norm_mem_range hσ b,
    algebraMap_norm_fixedSubfield_two_of_mem_pos_or_neg hα hn hσ hb,
    IsGalois.mem_range_algebraMap_iff_fixed]
  have hc : (σ ^ k) (b ^ 2) = b ^ 2 := by
    rcases hb with hb | hb
    · rw [mem_eigenspacePos_iff] at hb
      rw [map_pow, hb]
    · exact (mem_eigenspacePos_iff σ k (b ^ 2)).mp
        (sq_mem_eigenspacePos_of_mem_eigenspaceNeg hb)
  have hσ_base : σ (∏ j ∈ Finset.range k, (σ ^ (2 * j)) (b ^ 2)) =
      ∏ j ∈ Finset.range k, (σ ^ (2 * j)) (b ^ 2) := by
    rw [prod_even_pow_eq_prod_pow_of_odd hk hc]
    exact apply_prod_range_eq_self hk.pos hc
  have hσ_fix : σ ((∏ j ∈ Finset.range k, (σ ^ (2 * j)) (b ^ 2)) ^ (2 ^ (α - 2))) =
      (∏ j ∈ Finset.range k, (σ ^ (2 * j)) (b ^ 2)) ^ (2 ^ (α - 2)) := by
    rw [map_pow, hσ_base]
  intro τ
  obtain ⟨m, rfl⟩ := hσ τ
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
      dsimp only at ih ⊢
      rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hσ_fix, ih]
  | pred m ih =>
      have hinv : σ⁻¹ ((∏ j ∈ Finset.range k, (σ ^ (2 * j)) (b ^ 2)) ^ (2 ^ (α - 2))) =
          (∏ j ∈ Finset.range k, (σ ^ (2 * j)) (b ^ 2)) ^ (2 ^ (α - 2)) := by
        apply σ.injective
        rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hσ_fix]
      dsimp only at ih ⊢
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hinv, ih]

private lemma bilinRank_skewForm_of_mem_pos_or_neg {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb_mem : b ∈ eigenspacePos K L σ k ∨ b ∈ eigenspaceNeg K L σ k) (hb : b ≠ 0) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) = Module.finrank K L - 2 := by
  have hord_pos : 0 < Module.finrank K L := Module.finrank_pos
  have heven : 2 ∣ Module.finrank K L := by
    have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hn, hpow, mul_assoc]
    exact dvd_mul_right 2 _
  have hord_eq : orderOf σ = 2 * (Module.finrank K L / 2) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank,
      Nat.mul_div_cancel' heven]
  have hdiv : Module.finrank K L / (Module.finrank K L / 2) = 2 := by
    rw [Nat.div_div_self heven hord_pos.ne']
  have hrk :=
    (bilinRank_skewForm_eq_sub_iff_not_nondegenerate σ hord_eq hb).mpr
      (not_nondegenerate_skewForm_of_mem_pos_or_neg hα hk hn hσ hb_mem)
  rwa [hdiv] at hrk

/-- Every skew-form $f_{b,\sigma}$ with $b \in V_1$ is degenerate. -/
theorem not_nondegenerate_skewForm_of_mem_eigenspacePos {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb : b ∈ eigenspacePos K L σ k) :
    ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate :=
  not_nondegenerate_skewForm_of_mem_pos_or_neg hα hk hn hσ (Or.inl hb)

/-- Every skew-form $f_{b,\sigma}$ with $b \in V_2$ is degenerate. -/
theorem not_nondegenerate_skewForm_of_mem_eigenspaceNeg {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb : b ∈ eigenspaceNeg K L σ k) :
    ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate :=
  not_nondegenerate_skewForm_of_mem_pos_or_neg hα hk hn hσ (Or.inr hb)

/-- For every nonzero $b \in V_1$, $\mathrm{rk}(f_{b,\sigma}) = n - 2$. -/
theorem bilinRank_skewForm_of_mem_eigenspacePos {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb_mem : b ∈ eigenspacePos K L σ k) (hb : b ≠ 0) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) = Module.finrank K L - 2 :=
  bilinRank_skewForm_of_mem_pos_or_neg hα hk hn hσ (Or.inl hb_mem) hb

/-- For every nonzero $b \in V_2$, $\mathrm{rk}(f_{b,\sigma}) = n - 2$. -/
theorem bilinRank_skewForm_of_mem_eigenspaceNeg {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {b : L}
    (hb_mem : b ∈ eigenspaceNeg K L σ k) (hb : b ≠ 0) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) = Module.finrank K L - 2 :=
  bilinRank_skewForm_of_mem_pos_or_neg hα hk hn hσ (Or.inr hb_mem) hb

/-- The image of $V_1$ under $b \mapsto f_{b,\sigma}$ is an $(n - 2)$-subspace of alternating
forms. -/
theorem isConstRankSubspace_map_skewFormMap_eigenspacePos {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    IsConstRankSubspace (Module.finrank K L - 2)
      ((eigenspacePos K L σ k).map (skewFormMap K L σ)) := by
  rintro f ⟨b, hb_mem, rfl⟩ hne
  have hb : b ≠ 0 := by
    rintro rfl
    apply hne
    rw [map_zero]
  exact bilinRank_skewForm_of_mem_eigenspacePos hα hk hn hσ hb_mem hb

/-- The image of $V_2$ under $b \mapsto f_{b,\sigma}$ is an $(n - 2)$-subspace of alternating
forms. -/
theorem isConstRankSubspace_map_skewFormMap_eigenspaceNeg {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    IsConstRankSubspace (Module.finrank K L - 2)
      ((eigenspaceNeg K L σ k).map (skewFormMap K L σ)) := by
  rintro f ⟨b, hb_mem, rfl⟩ hne
  have hb : b ≠ 0 := by
    rintro rfl
    apply hne
    rw [map_zero]
  exact bilinRank_skewForm_of_mem_eigenspaceNeg hα hk hn hσ hb_mem hb

/-- The image of $V_1$ under $b \mapsto f_{b,\sigma}$ has dimension $k$. -/
theorem finrank_map_skewFormMap_eigenspacePos {α k : ℕ} (hα : 2 ≤ α) (hk : Odd k)
    (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    Module.finrank K ((eigenspacePos K L σ k).map (skewFormMap K L σ)) = k := by
  rw [finrank_map_skewFormMap (sq_ne_one_of_finrank_eq_pow_mul hα hk hn hσ)]
  exact finrank_eigenspacePos_odd_part hk hn hσ

/-- When `char K ≠ 2`, the image of $V_2$ under $b \mapsto f_{b,\sigma}$ has dimension $k$. -/
theorem finrank_map_skewFormMap_eigenspaceNeg (h2 : (2 : K) ≠ 0) {α k : ℕ} (hα : 2 ≤ α)
    (hk : Odd k) (hn : Module.finrank K L = 2 ^ α * k) {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    Module.finrank K ((eigenspaceNeg K L σ k).map (skewFormMap K L σ)) = k := by
  rw [finrank_map_skewFormMap (sq_ne_one_of_finrank_eq_pow_mul hα hk hn hσ)]
  exact finrank_eigenspaceNeg_odd_part h2 hα hk hn hσ

end DegeneracyV1V2

end Papers.arxiv_2310_03340
