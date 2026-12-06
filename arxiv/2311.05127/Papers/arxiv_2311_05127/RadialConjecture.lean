module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Paige Bright, Ben Lund, and Thang Pham, "On a radial projection conjecture and pinned directions
   in finite spaces", arXiv:2311.05127 (v2), https://arxiv.org/abs/2311.05127. Original paper
   copyright (c) 2023-2025 Paige Bright, Ben Lund, and Thang Pham, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.RadialProjection.Basic

import Mathlib.Tactic.NormNum.Prime
import PaperLib.Combinatorics.Additive.RadialProjection.ExceptionalSet
import PaperLib.Combinatorics.Additive.RadialProjection.SubspaceSampling
import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import Papers.arxiv_2311_05127.FiniteGeometry
import Papers.arxiv_2311_05127.LargeSetBound

/-!
# Resolution of the Finite-Field Radial Projection Conjecture in $\mathbb{F}_q^d$

This module formalizes Theorem 3.4 (the codimension-$1$ small-set bound of Lund, Pham, and Thu),
Theorem 1.1 (the resolution of the finite-field radial projection conjecture in all intermediate
dimensions $k \in \{1, \dots, d - 1\}$), its Section 3 subspace-sampling reduction to codimension
$1$, and its affine-subspace tightness and concrete witnesses on `Fin d → F` from Paige Bright,
Ben Lund, and Thang Pham, *On a radial projection conjecture and pinned directions in finite
spaces* (`arXiv:2311.05127v2`, Sections 1 and 3), proved unconditionally under standard Lean axioms:

- **Theorem 3.4 (Codimension-$1$ small-set radial projection bound on `Fin d → F`, after Lund,
  Pham, and Thu, Theorem 1.4)**: for any nonempty $E \subseteq F^d$ with
  $|E| < 100^{-1} q^{d-1}$ (and more generally $|E| \le 100^{-1} q^{d-1}$), at most $8 q^{d-1}$
  centers $y \in F^d$ satisfy $|\pi^y(E)| \le 10^{-1} |E|$
  (`ncard_radialProj_le_ten_inv_le_of_le_fin`, `ncard_radialProj_le_ten_inv_le_fin`), proved via a
  $2$-rich line second-moment and variance discrepancy argument.
- **Theorem 1.1 (Resolution of the finite-field radial projection conjecture in $\mathbb{F}_q^d$)**:
  for any finite field $F$ of cardinality $q = |F|$, integer $k \in \{1, \dots, d - 1\}$, and
  subset $E \subseteq F^d$ satisfying $q^{k-1} \le |E| \le 100^{-1} q^k$, at most $40 q^k$ centers
  $y \in F^d$ satisfy $|\pi^y(E)| \le 50^{-1} |E|$ (`ncard_radialProj_le_fifty_inv_le_fin`,
  `ncard_radialProj_le_fifty_inv_le_of_mem_Icc_fin`), proved by combining Lemma 3.2, Lemma 3.1,
  quotient radial-projection monotonicity, linear-equivalence transfer to `Fin (k + 1) → F`, and
  Theorem 3.4.
- **Full-range strict-threshold bound and low-cardinality regime**: for $1 \le k \le d - 1$ and
  $q^{k-1} < |E| \le q^k$, the stricter estimate
  $|\{y \in F^d : |\pi^y(E)| < 50^{-1} |E|\}| \le 10 q^k$ also holds
  (`ncard_radialProj_lt_fifty_inv_le_fin`,
  `ncard_radialProj_lt_fifty_inv_le_half_pow_of_le_five_mul`,
  `ncard_radialProj_lt_fortySix_inv_le_codim_one_fin`,
  `ncard_radialProj_lt_fifty_inv_le_codim_one_fin`).
- **Tightness up to constants and intended-domain witnesses**: for any affine $k$-plane
  $\Lambda \subseteq F^d$ and subset $E \subseteq \Lambda$ with $q^{k-1} \le |E|$, every
  $y \in \Lambda$ satisfies $|\pi^y(E)| \le \binom{k}{1}_q < 2 |E|$ and at least $q^k$ centers
  achieve $|\pi^y(E)| \le \binom{k}{1}_q$ (`ncard_radialProj_affineSubspace_lt_two_mul_fin`),
  accompanied by a concrete Theorem 1.1 tightness witness on `Fin 3 → ZMod 5003` ($k = 1$,
  $|E| = 50$) and full-plane witnesses on $\mathbb{F}_{53}^3$ and $\mathbb{F}_{53}^4$
  (`exists_zmod5003_conjFF_tight_witness`, `ncard_radialProj_affineSubspace_tight_fin`,
  `ncard_radialProj_plane_fin_three_zmod_fifty_three`,
  `ncard_radialProj_plane_fin_four_zmod_fifty_three`).

## Main declarations

- `Papers.arxiv_2311_05127.ncard_radialProj_le_ten_inv_le_of_le_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_le_ten_inv_le_fin`
- `Papers.arxiv_2311_05127.ncard_radialProj_le_fifty_inv_le_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_le_fifty_inv_le_of_mem_Icc_fin`
- `Papers.arxiv_2311_05127.ncard_radialProj_lt_fortySix_inv_le_codim_one_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_lt_fifty_inv_le_codim_one_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_lt_fifty_inv_le_half_pow_of_le_five_mul`,
  `Papers.arxiv_2311_05127.ncard_radialProj_lt_fifty_inv_le_fin`
- `Papers.arxiv_2311_05127.ncard_radialProj_affineSubspace_lt_two_mul_fin`,
  `Papers.arxiv_2311_05127.exists_zmod5003_conjFF_tight_witness`,
  `Papers.arxiv_2311_05127.ncard_radialProj_affineSubspace_tight_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_plane_fin_three_zmod_fifty_three`,
  `Papers.arxiv_2311_05127.ncard_radialProj_plane_fin_four_zmod_fifty_three`

## Source correspondence

- `Arxiv_2025__1_.tex` (`arXiv:2311.05127v2`):
  - Theorem 3.4 (Section 3, cited from Lund, Pham, and Thu, *Proc. Amer. Math. Soc.* 153(5)
    (2025), 2169–2183, Theorem 1.4): `ncard_radialProj_le_ten_inv_le_of_le_fin`,
    `ncard_radialProj_le_ten_inv_le_fin`.
  - Theorem 1.1 (Section 1 and Section 3 proof): `ncard_radialProj_le_fifty_inv_le_fin`,
    `ncard_radialProj_le_fifty_inv_le_of_mem_Icc_fin`.
  - Section 1 tightness remarks (affine $k$-plane bound $|\pi^y(E)| \le (q^k - 1)/(q - 1) < 2 |E|$
    and constant-factor tightness of $40 q^k$):
    `ncard_radialProj_affineSubspace_lt_two_mul_fin`, `exists_zmod5003_conjFF_tight_witness`,
    `ncard_radialProj_affineSubspace_tight_fin`,
    `ncard_radialProj_plane_fin_three_zmod_fifty_three`,
    `ncard_radialProj_plane_fin_four_zmod_fifty_three`.
-/

@[expose] public section

namespace Papers.arxiv_2311_05127

open PaperLib PaperLib.AffineSubspace PaperLib.Submodule

section SmallSetCodimOne

private lemma twoRich_moment_bounds {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (A : Set V)
    (L2 : Finset {ℓ : AffineSubspace F V // IsAffineLine F ℓ})
    (hL2 : ∀ ℓ ∈ L2, 2 ≤ (A ∩ (ℓ.1 : Set V)).ncard) :
    (∑ ℓ ∈ L2, (A ∩ (ℓ.1 : Set V)).ncard) ≤ A.ncard * (A.ncard - 1) ∧
      (∑ ℓ ∈ L2, (A ∩ (ℓ.1 : Set V)).ncard ^ 2) ≤ 2 * (A.ncard * (A.ncard - 1)) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have h1 : (∑ ℓ ∈ L2, (A ∩ (ℓ.1 : Set V)).ncard) ≤ A.ncard * (A.ncard - 1) := by
    rw [← sum_ncard_inter_mul_sub_one_isAffineLine (F := F) (V := V) A]
    refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    have h2 := hL2 ℓ hℓ
    calc (A ∩ (ℓ.1 : Set V)).ncard
        = (A ∩ (ℓ.1 : Set V)).ncard * 1 := (Nat.mul_one _).symm
      _ ≤ (A ∩ (ℓ.1 : Set V)).ncard * ((A ∩ (ℓ.1 : Set V)).ncard - 1) :=
          Nat.mul_le_mul_left _ (by omega)
  have h2 : (∑ ℓ ∈ L2, (A ∩ (ℓ.1 : Set V)).ncard ^ 2) ≤ 2 * (A.ncard * (A.ncard - 1)) := by
    rw [← sum_ncard_inter_mul_sub_one_isAffineLine (F := F) (V := V) A, Finset.mul_sum]
    refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hL2 ℓ hℓ)
    rw [hm, (by omega : 2 + m - 1 = 1 + m)]
    nlinarith
  exact ⟨h1, h2⟩

private lemma twoRich_weighted_lower {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (A U : Set V)
    (L2 : Finset {ℓ : AffineSubspace F V // IsAffineLine F ℓ})
    (hL2 : ∀ ℓ : {ℓ : AffineSubspace F V // IsAffineLine F ℓ},
      2 ≤ (A ∩ (ℓ.1 : Set V)).ncard → ℓ ∈ L2)
    (hA2 : 2 ≤ A.ncard)
    (hU : ∀ w ∈ U, ((radialProj F w A).ncard : ℝ) ≤ 10⁻¹ * (A.ncard : ℝ)) :
    (9 / 10 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ) ≤
      ∑ ℓ ∈ L2, ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) * ((U ∩ (ℓ.1 : Set V)).ncard : ℝ) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have hpt : ∀ w ∈ U.toFinset, (9 / 10 : ℝ) * (A.ncard : ℝ) ≤
      ∑ ℓ ∈ L2, if w ∈ ℓ.1 then ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) else 0 := by
    intro w hw
    let Lw : Finset (AffineSubspace F V) := (radialProj F w A).toFinset
    have hA_le_sum : A.ncard ≤ ∑ ℓ ∈ Lw, (A ∩ (ℓ : Set V)).ncard :=
      le_sum_finset_ncard_inter_of_radialProj_subset hA2 (fun _ hℓ ↦ Set.mem_toFinset.mpr hℓ)
    let Lw_poor := Lw.filter (fun ℓ : AffineSubspace F V ↦ (A ∩ (ℓ : Set V)).ncard < 2)
    let Lw_rich := Lw.filter (fun ℓ : AffineSubspace F V ↦ 2 ≤ (A ∩ (ℓ : Set V)).ncard)
    have hpart : (∑ ℓ ∈ Lw, (A ∩ (ℓ : Set V)).ncard) =
        (∑ ℓ ∈ Lw_poor, (A ∩ (ℓ : Set V)).ncard) + ∑ ℓ ∈ Lw_rich, (A ∩ (ℓ : Set V)).ncard := by
      rw [← Finset.sum_filter_add_sum_filter_not Lw
        (fun ℓ : AffineSubspace F V ↦ (A ∩ (ℓ : Set V)).ncard < 2)]
      congr 2
      ext ℓ
      simp only [Lw_rich, Finset.mem_filter, not_lt]
    have hpoor_nat : (∑ ℓ ∈ Lw_poor, (A ∩ (ℓ : Set V)).ncard) ≤ (radialProj F w A).ncard := by
      have hcard_le : Lw_poor.card ≤ (radialProj F w A).ncard := by
        rw [Set.ncard_eq_toFinset_card' (radialProj F w A)]
        exact Finset.card_filter_le Lw _
      exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun ℓ hℓ ↦ by
        have := (Finset.mem_filter.mp hℓ).2
        omega).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact hcard_le)
    have hrich_le : (∑ ℓ ∈ Lw_rich, ((A ∩ (ℓ : Set V)).ncard : ℝ)) ≤
        ∑ ℓ ∈ L2, if w ∈ ℓ.1 then ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) else 0 := by
      let emb : {ℓ : AffineSubspace F V // ℓ ∈ Lw_rich} ↪
          {ℓ : AffineSubspace F V // IsAffineLine F ℓ} :=
        ⟨fun ℓ ↦ ⟨ℓ.1, isAffineLine_of_mem_radialProj
            (Set.mem_toFinset.mp (Finset.mem_filter.mp ℓ.2).1)⟩,
          fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
      have himg_sub : Finset.univ.map emb ⊆ L2 := by
        intro ℓ hℓ
        rcases Finset.mem_map.mp hℓ with ⟨ℓ₀, -, rfl⟩
        exact hL2 (emb ℓ₀) (Finset.mem_filter.mp ℓ₀.2).2
      rw [← Finset.sum_coe_sort Lw_rich]
      have heq_map : (∑ ℓ : {ℓ // ℓ ∈ Lw_rich}, ((A ∩ (ℓ.1 : Set V)).ncard : ℝ)) =
          ∑ ℓ ∈ Finset.univ.map emb, if w ∈ ℓ.1 then ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) else 0 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        dsimp only [emb, Function.Embedding.coeFn_mk]
        split_ifs with h
        · rfl
        · exact absurd
            (mem_of_mem_radialProj (Set.mem_toFinset.mp (Finset.mem_filter.mp ℓ.2).1)) h
      rw [heq_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
    have hA_real : (A.ncard : ℝ) ≤
        ((radialProj F w A).ncard : ℝ) + ∑ ℓ ∈ Lw_rich, ((A ∩ (ℓ : Set V)).ncard : ℝ) := by
      exact_mod_cast (by omega :
        A.ncard ≤ (radialProj F w A).ncard + ∑ ℓ ∈ Lw_rich, (A ∩ (ℓ : Set V)).ncard)
    have hw_le := hU w (Set.mem_toFinset.mp hw)
    linarith
  have hsum_U : (9 / 10 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ) ≤
      ∑ w ∈ U.toFinset, ∑ ℓ ∈ L2, if w ∈ ℓ.1 then ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) else 0 := by
    have hcardU : (U.ncard : ℝ) = (U.toFinset.card : ℝ) := by
      exact_mod_cast Set.ncard_eq_toFinset_card' U
    calc (9 / 10 : ℝ) * (U.ncard : ℝ) * (A.ncard : ℝ)
        = ∑ _w ∈ U.toFinset, (9 / 10 : ℝ) * (A.ncard : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hcardU]
          ring
      _ ≤ ∑ w ∈ U.toFinset, ∑ ℓ ∈ L2, if w ∈ ℓ.1 then ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) else 0 :=
          Finset.sum_le_sum hpt
  refine hsum_U.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hite : ∀ w : V, (if w ∈ ℓ.1 then ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) else 0) =
      ((A ∩ (ℓ.1 : Set V)).ncard : ℝ) * (if w ∈ ℓ.1 then (1 : ℝ) else 0) := fun w ↦ by
    by_cases hw : w ∈ ℓ.1 <;> simp [hw]
  simp_rw [hite, ← Finset.mul_sum]
  congr 1
  have hnat : (U ∩ (ℓ.1 : Set V)).ncard = (U.toFinset.filter (· ∈ ℓ.1)).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext w
    simp
  rw [hnat, Finset.card_filter]
  push_cast
  rfl

/-- **Theorem 3.4** (non-strict upper bound form, after Lund–Pham–Thu, Theorem 1.4): over a finite
field $F$ of cardinality $q = |F|$, for any nonempty subset $E \subseteq F^d$ satisfying
$|E| \le 100^{-1} q^{d-1}$, at most $8 q^{d-1}$ centers $y \in F^d$ satisfy
$|\pi^y(E)| \le 10^{-1} |E|$. -/
theorem ncard_radialProj_le_ten_inv_le_of_le_fin {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (E : Set (Fin d → F)) (hE_ne : E.Nonempty)
    (hE_upp : (E.ncard : ℝ) ≤ 100⁻¹ * (Fintype.card F : ℝ) ^ (d - 1)) :
    {y : Fin d → F |
        ((radialProj F y E).ncard : ℝ) ≤ 10⁻¹ * (E.ncard : ℝ)}.ncard ≤
      8 * Fintype.card F ^ (d - 1) := by
  classical
  set q : ℕ := Fintype.card F
  let U : Set (Fin d → F) :=
    {y : Fin d → F | ((radialProj F y E).ncard : ℝ) ≤ 10⁻¹ * (E.ncard : ℝ)}
  have hE1 : 1 ≤ E.ncard := (Set.ncard_pos (Set.toFinite E)).mpr hE_ne
  have hP_ge100 : (100 : ℝ) ≤ (q : ℝ) ^ (d - 1) := by
    have hE1_real : (1 : ℝ) ≤ (E.ncard : ℝ) := by exact_mod_cast hE1
    linarith
  have hd_sub_pos : 1 ≤ d - 1 := by
    by_contra! hd0
    have hd0' : d - 1 = 0 := by omega
    rw [hd0', pow_zero] at hP_ge100
    linarith
  have hd1 : 1 ≤ d := by omega
  have hP_nat_ge1 : 1 ≤ q ^ (d - 1) := Nat.one_le_pow (d - 1) q Fintype.card_pos
  rcases eq_or_lt_of_le hE1 with hE_eq1 | hE_gt1
  · obtain ⟨x₀, rfl⟩ := Set.ncard_eq_one.mp hE_eq1.symm
    have hU_sub : U ⊆ {x₀} := by
      intro y hy
      rw [Set.mem_singleton_iff]
      by_contra hy_ne
      have hmem :
          affineSpan F ({y, x₀} : Set (Fin d → F)) ∈ radialProj F y ({x₀} : Set (Fin d → F)) :=
        mem_radialProj_iff.mpr ⟨x₀, rfl, Ne.symm hy_ne, rfl⟩
      have hpos : 1 ≤ (radialProj F y ({x₀} : Set (Fin d → F))).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
      have h1_real : (1 : ℝ) ≤ ((radialProj F y ({x₀} : Set (Fin d → F))).ncard : ℝ) :=
        Nat.one_le_cast.mpr hpos
      have hy' : ((radialProj F y ({x₀} : Set (Fin d → F))).ncard : ℝ) ≤
          10⁻¹ * (({x₀} : Set (Fin d → F)).ncard : ℝ) := hy
      rw [Set.ncard_singleton, Nat.cast_one] at hy'
      linarith
    have hU_le1 : U.ncard ≤ 1 := (Set.ncard_le_ncard hU_sub).trans_eq (Set.ncard_singleton x₀)
    change U.ncard ≤ 8 * q ^ (d - 1)
    omega
  · have hE2 : 2 ≤ E.ncard := by omega
    rcases le_or_gt E.ncard 9 with hE9 | hE10
    · have hemp : U = ∅ := by
        ext y
        simp only [U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h1 : (1 : ℝ) ≤ ((radialProj F y E).ncard : ℝ) :=
          Nat.one_le_cast.mpr (one_le_ncard_radialProj_of_two_le_ncard F y hE2)
        have hE9_real : (E.ncard : ℝ) ≤ 9 := by exact_mod_cast hE9
        linarith
      change U.ncard ≤ 8 * q ^ (d - 1)
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · rcases eq_or_lt_of_le (by omega : 10 ≤ E.ncard) with hE_eq10 | hE11
      · have hU_sub : U ⊆ {y : Fin d → F | (radialProj F y E).ncard ≤ 1} := by
          intro y hy
          rw [Set.mem_ofPred_eq] at hy ⊢
          have hy_real : ((radialProj F y E).ncard : ℝ) ≤ (1 : ℕ) := by
            rw [← hE_eq10] at hy
            norm_num at hy ⊢
            exact hy
          exact Nat.cast_le.mp hy_real
        have hq_le_P : q ≤ q ^ (d - 1) :=
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ (d - 1) := Nat.pow_le_pow_right Fintype.card_pos hd_sub_pos
        have hU_le_q : U.ncard ≤ q :=
          (Set.ncard_le_ncard hU_sub).trans (ncard_radialProj_le_one_le_card_fin hE2)
        change U.ncard ≤ 8 * q ^ (d - 1)
        omega
      · rcases eq_or_ne U.ncard 0 with hU0 | hU_ne
        · change U.ncard ≤ 8 * q ^ (d - 1)
          rw [hU0]
          exact Nat.zero_le _
        · have hU_nonempty : U.Nonempty := Set.nonempty_of_ncard_ne_zero hU_ne
          obtain ⟨y₀, hy₀⟩ := hU_nonempty
          have hq11 : 11 ≤ q := by
            by_contra! hq10
            have hdeg : (E \ {y₀}).ncard ≤ (q - 1) * (radialProj F y₀ E).ncard :=
              ncard_diff_singleton_le_mul_ncard_radialProj F y₀ E
            have hdiff_add : E.ncard ≤ (E \ {y₀}).ncard + 1 := by
              by_cases hy₀E : y₀ ∈ E
              · exact (Set.ncard_sdiff_singleton_add_one hy₀E (Set.toFinite E)).ge
              · rw [Set.sdiff_singleton_eq_self hy₀E]
                omega
            have hq9 : (q - 1) * (radialProj F y₀ E).ncard ≤ 9 * (radialProj F y₀ E).ncard :=
              Nat.mul_le_mul_right _ (by omega)
            have hrad_le : 10 * (radialProj F y₀ E).ncard ≤ E.ncard := by
              have hreal : ((10 * (radialProj F y₀ E).ncard : ℕ) : ℝ) ≤ (E.ncard : ℝ) := by
                have hy₀' : ((radialProj F y₀ E).ncard : ℝ) ≤ 10⁻¹ * (E.ncard : ℝ) := hy₀
                push_cast
                linarith
              exact Nat.cast_le.mp hreal
            omega
          have hU_pos : (0 : ℝ) < (U.ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU_ne)
          have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
          set P : ℝ := (q : ℝ) ^ (d - 1) with hP_def
          have hP_pos : (0 : ℝ) < P := by linarith
          let LAll := {ℓ : AffineSubspace F (Fin d → F) // IsAffineLine F ℓ}
          let L2 := (Finset.univ : Finset LAll).filter
            (fun ℓ ↦ 2 ≤ (E ∩ (ℓ.1 : Set (Fin d → F))).ncard)
          have hlow := twoRich_weighted_lower E U L2
            (fun ℓ h2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h2⟩) hE2 (fun _ hw ↦ hw)
          obtain ⟨hm1_nat, hm2_nat⟩ :=
            twoRich_moment_bounds E L2 (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
          have hpair_le : E.ncard * (E.ncard - 1) ≤ E.ncard ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          have hm1_real :
              (∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ)) ≤ (E.ncard : ℝ) ^ 2 := by
            exact_mod_cast hm1_nat.trans hpair_le
          have hm2_real :
              (∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) ^ 2) ≤
                2 * (E.ncard : ℝ) ^ 2 := by
            exact_mod_cast hm2_nat.trans (Nat.mul_le_mul_left 2 hpair_le)
          set μU : ℝ := (U.ncard : ℝ) / P with hμU_def
          have hsplit :
              (∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) *
                  ((U ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ)) =
                μU * (∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ)) +
                  ∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) *
                    (((U ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) - μU) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hmean_le :
              μU * (∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ)) ≤
                (1 / 100 : ℝ) * (U.ncard : ℝ) * (E.ncard : ℝ) := by
            have hμU_nonneg : (0 : ℝ) ≤ μU := div_nonneg hU_pos.le hP_pos.le
            have hE_sq : (E.ncard : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * P * (E.ncard : ℝ) := by
              rw [sq]
              have hE_upp' : (E.ncard : ℝ) ≤ (1 / 100 : ℝ) * P := by
                simpa [hP_def, one_div] using hE_upp
              exact mul_le_mul_of_nonneg_right hE_upp' hE_pos.le
            calc μU * (∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ))
                ≤ μU * ((1 / 100 : ℝ) * P * (E.ncard : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hm1_real.trans hE_sq) hμU_nonneg
              _ = (1 / 100 : ℝ) * (U.ncard : ℝ) * (E.ncard : ℝ) := by
                  rw [hμU_def]
                  field_simp [hP_pos.ne']
          have hdev_low :
              (89 / 100 : ℝ) * (U.ncard : ℝ) * (E.ncard : ℝ) ≤
                ∑ ℓ ∈ L2, ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) *
                  (((U ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) - μU) := by
            linarith
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq L2
            (fun ℓ ↦ ((E ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ))
            (fun ℓ ↦ ((U ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) - μU)
          have hfin_d : 1 ≤ Module.finrank F (Fin d → F) := by
            rwa [Module.finrank_fin_fun]
          have hvar_all :=
            sum_sq_ncard_inter_sub_div_lt (F := F) (V := Fin d → F) (A := U) hfin_d ⟨y₀, hy₀⟩
          rw [Module.finrank_fin_fun] at hvar_all
          have hq_rat : (q : ℝ) / ((q : ℝ) - 1) ≤ (11 / 10 : ℝ) := by
            have hq_real : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq11
            rw [div_le_iff₀ (by linarith)]
            linarith
          have hvar_L2 :
              (∑ ℓ ∈ L2, (((U ∩ (ℓ.1 : Set (Fin d → F))).ncard : ℝ) - μU) ^ 2) ≤
                (11 / 10 : ℝ) * P * (U.ncard : ℝ) :=
            ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hvar_all.le).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_rat hP_pos.le) hU_pos.le)
          have hsq_comb := ((pow_le_pow_left₀ (by positivity) hdev_low 2).trans hcs).trans
            (mul_le_mul hm2_real hvar_L2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
          have hU_le_real : (U.ncard : ℝ) ≤ ((8 * q ^ (d - 1) : ℕ) : ℝ) := by
            have hmul :
                ((7921 / 10000 : ℝ) * (U.ncard : ℝ)) * ((U.ncard : ℝ) * (E.ncard : ℝ) ^ 2) ≤
                  ((22 / 10 : ℝ) * P) * ((U.ncard : ℝ) * (E.ncard : ℝ) ^ 2) := by
              linarith
            have hlin := le_of_mul_le_mul_right hmul
              (by positivity : (0 : ℝ) < (U.ncard : ℝ) * (E.ncard : ℝ) ^ 2)
            simpa [hP_def] using (by linarith : (U.ncard : ℝ) ≤ 8 * P)
          exact Nat.cast_le.mp hU_le_real

/-- **Theorem 3.4** (`arXiv:2311.05127v2`, Section 3; Lund–Pham–Thu, Theorem 1.4): let
$E \subseteq \mathbb{F}_q^d$ be a nonempty subset with $|E| < 100^{-1} q^{d-1}$. Then
$\#\{y \in \mathbb{F}_q^d : |\pi^y(E)| \le 10^{-1} |E|\} \le 8 q^{d-1}$. -/
theorem ncard_radialProj_le_ten_inv_le_fin {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (E : Set (Fin d → F)) (hE_ne : E.Nonempty)
    (hE_upp : (E.ncard : ℝ) < 100⁻¹ * (Fintype.card F : ℝ) ^ (d - 1)) :
    {y : Fin d → F |
        ((radialProj F y E).ncard : ℝ) ≤ 10⁻¹ * (E.ncard : ℝ)}.ncard ≤
      8 * Fintype.card F ^ (d - 1) :=
  ncard_radialProj_le_ten_inv_le_of_le_fin E hE_ne hE_upp.le

end SmallSetCodimOne

section MainTheoremV2

/-- **Theorem 1.1** (`arXiv:2311.05127v2`, Section 1, resolution of the finite-field radial
projection conjecture): let $1 \le k \le d - 1$ and $E \subseteq \mathbb{F}_q^d$ with
$q^{k-1} \le |E| \le 100^{-1} q^k$. Then
$\#\{y \in \mathbb{F}_q^d : |\pi^y(E)| \le 50^{-1} |E|\} \le 40 q^k$. -/
theorem ncard_radialProj_le_fifty_inv_le_fin {F : Type*} [Field F] [Fintype F]
    {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1) (E : Set (Fin d → F))
    (hE_low : Fintype.card F ^ (k - 1) ≤ E.ncard)
    (hE_upp : (E.ncard : ℝ) ≤ 100⁻¹ * (Fintype.card F : ℝ) ^ k) :
    {y : Fin d → F |
        ((radialProj F y E).ncard : ℝ) ≤ 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
      40 * Fintype.card F ^ k := by
  set q : ℕ := Fintype.card F
  let T : Set (Fin d → F) :=
    {y : Fin d → F | ((radialProj F y E).ncard : ℝ) ≤ 50⁻¹ * (E.ncard : ℝ)}
  have hqk1_pos : 1 ≤ q ^ (k - 1) := Nat.one_le_pow (k - 1) q Fintype.card_pos
  have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q Fintype.card_pos
  have hE1 : 1 ≤ E.ncard := le_trans hqk1_pos hE_low
  rcases eq_or_lt_of_le hE1 with hE_eq1 | hE_gt1
  · obtain ⟨x₀, rfl⟩ := Set.ncard_eq_one.mp hE_eq1.symm
    have hT_sub : T ⊆ {x₀} := by
      intro y hy
      rw [Set.mem_singleton_iff]
      by_contra hy_ne
      have hmem :
          affineSpan F ({y, x₀} : Set (Fin d → F)) ∈ radialProj F y ({x₀} : Set (Fin d → F)) :=
        mem_radialProj_iff.mpr ⟨x₀, rfl, Ne.symm hy_ne, rfl⟩
      have hpos : 1 ≤ (radialProj F y ({x₀} : Set (Fin d → F))).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
      have h1_real : (1 : ℝ) ≤ ((radialProj F y ({x₀} : Set (Fin d → F))).ncard : ℝ) :=
        Nat.one_le_cast.mpr hpos
      have hy' : ((radialProj F y ({x₀} : Set (Fin d → F))).ncard : ℝ) ≤
          50⁻¹ * (({x₀} : Set (Fin d → F)).ncard : ℝ) := hy
      rw [Set.ncard_singleton, Nat.cast_one] at hy'
      linarith
    have hT_le1 : T.ncard ≤ 1 := (Set.ncard_le_ncard hT_sub).trans_eq (Set.ncard_singleton x₀)
    change T.ncard ≤ 40 * q ^ k
    omega
  · have hE2 : 2 ≤ E.ncard := by omega
    rcases le_or_gt E.ncard 49 with hE49 | hE50
    · have hemp : T = ∅ := by
        ext y
        simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h1 : (1 : ℝ) ≤ ((radialProj F y E).ncard : ℝ) :=
          Nat.one_le_cast.mpr (one_le_ncard_radialProj_of_two_le_ncard F y hE2)
        have hE49_real : (E.ncard : ℝ) ≤ 49 := by exact_mod_cast hE49
        linarith
      change T.ncard ≤ 40 * q ^ k
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · rcases eq_or_lt_of_le (by omega : 50 ≤ E.ncard) with hE_eq50 | hE51
      · have hT_sub : T ⊆ {y : Fin d → F | (radialProj F y E).ncard ≤ 1} := by
          intro y hy
          rw [Set.mem_ofPred_eq] at hy ⊢
          have hy_real : ((radialProj F y E).ncard : ℝ) ≤ (1 : ℕ) := by
            rw [← hE_eq50] at hy
            norm_num at hy ⊢
            exact hy
          exact Nat.cast_le.mp hy_real
        have hq_le_qk : q ≤ q ^ k :=
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ k := Nat.pow_le_pow_right Fintype.card_pos hk1
        have hT_le_q : T.ncard ≤ q :=
          (Set.ncard_le_ncard hT_sub).trans (ncard_radialProj_le_one_le_card_fin hE2)
        change T.ncard ≤ 40 * q ^ k
        omega
      · have hk_lt_d : k < d := by omega
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hE_gt49 : (49 : ℝ) < (E.ncard : ℝ) := by exact_mod_cast (by omega : 49 < E.ncard)
        have hT_sub_weak :
            T ⊆ {y : Fin d → F | ((radialProj F y E).ncard : ℝ) < 49⁻¹ * (E.ncard : ℝ)} := by
          intro y hy
          rw [Set.mem_ofPred_eq] at hy ⊢
          linarith
        have hweak :=
          (Nat.cast_le (α := ℝ).mpr (Set.ncard_le_ncard hT_sub_weak)).trans_lt
            (ncard_radialProj_lt_inv_mul_lt_fin E (C := 49) (by norm_num) hE_gt49)
        have hT_high : T.ncard ≤ q ^ (k + 1) := by
          have hT_le_real : (T.ncard : ℝ) ≤ ((q ^ (k + 1) : ℕ) : ℝ) := by
            have hbound : (49 - 1 : ℝ)⁻¹ * (q : ℝ) * (E.ncard : ℝ) ≤ (q : ℝ) ^ (k + 1) := by
              have hqk_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ k := pow_nonneg hq_pos.le k
              calc (49 - 1 : ℝ)⁻¹ * (q : ℝ) * (E.ncard : ℝ)
                  ≤ (49 - 1 : ℝ)⁻¹ * (q : ℝ) * (100⁻¹ * (q : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_left hE_upp (by positivity)
                _ = (1 / 4800 : ℝ) * ((q : ℝ) * (q : ℝ) ^ k) := by ring
                _ ≤ 1 * ((q : ℝ) * (q : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hq_pos.le hqk_nonneg)
                _ = (q : ℝ) ^ (k + 1) := by rw [one_mul, pow_succ']
            rw [Nat.cast_pow]
            exact hweak.le.trans hbound
          exact Nat.cast_le.mp hT_le_real
        have hE_high : E.ncard ≤ q ^ (k + 1) := by
          have hE_le_real : (E.ncard : ℝ) ≤ ((q ^ (k + 1) : ℕ) : ℝ) := by
            have hqk_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ k := pow_nonneg hq_pos.le k
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
            have hpow_le : (q : ℝ) ^ k ≤ (q : ℝ) ^ (k + 1) := by
              rw [pow_succ']
              nlinarith
            rw [Nat.cast_pow]
            linarith
          exact Nat.cast_le.mp hE_le_real
        obtain ⟨Γ, hΓ_dim, hE_im, hT_im⟩ :=
          exists_subspace_ncard_mkQ_image_ge_of_le_fin hk_lt_d hE_high hT_high
        obtain ⟨-, ⟨e⟩⟩ := finrank_quotient_fin_of_finrank_eq hk_lt_d hΓ_dim
        have : Finite ((Fin d → F) ⧸ Γ) := Finite.of_equiv _ e.symm.toEquiv
        let E₁ : Set ((Fin d → F) ⧸ Γ) := Submodule.mkQ Γ '' E
        let T₁ : Set ((Fin d → F) ⧸ Γ) := Submodule.mkQ Γ '' T
        let E' : Set (Fin (k + 1) → F) := e '' E₁
        have hE'_card : E'.ncard = E₁.ncard := Set.ncard_image_of_injective E₁ e.injective
        have hE'_ne : E'.Nonempty := by
          have hE₁_pos : 0 < E₁.ncard := by
            have hE₁_real : (0 : ℝ) < (E₁.ncard : ℝ) := by linarith
            exact Nat.cast_pos.mp hE₁_real
          exact (Set.ncard_pos (Set.toFinite E')).mp (hE'_card.symm ▸ hE₁_pos)
        have hE'_upp : (E'.ncard : ℝ) ≤ 100⁻¹ * (q : ℝ) ^ ((k + 1) - 1) := by
          rw [Nat.add_sub_cancel, hE'_card]
          have hle_E : (E₁.ncard : ℝ) ≤ (E.ncard : ℝ) :=
            Nat.cast_le.mpr (Set.ncard_image_le (Set.toFinite E))
          exact hle_E.trans hE_upp
        have hT₁_sub50 :
            T₁ ⊆ {w : (Fin d → F) ⧸ Γ |
              ((radialProj F w E₁).ncard : ℝ) ≤ 50⁻¹ * (E.ncard : ℝ)} :=
          mkQ_image_exceptional_subset_fin Γ E (50⁻¹ * (E.ncard : ℝ))
        have hT₁_sub10 :
            T₁ ⊆ {w : (Fin d → F) ⧸ Γ |
              ((radialProj F w E₁).ncard : ℝ) ≤ 10⁻¹ * (E₁.ncard : ℝ)} := by
          intro w hw
          have hw50 := hT₁_sub50 hw
          rw [Set.mem_ofPred_eq] at hw50 ⊢
          linarith
        have hquot_le :
            {w : (Fin d → F) ⧸ Γ |
                ((radialProj F w E₁).ncard : ℝ) ≤ 10⁻¹ * (E₁.ncard : ℝ)}.ncard ≤
              8 * q ^ k := by
          rw [← ncard_radialProj_le_linearEquiv e E₁ (10⁻¹ * (E₁.ncard : ℝ)), ← hE'_card]
          simpa only [Nat.add_sub_cancel] using
            ncard_radialProj_le_ten_inv_le_of_le_fin E' hE'_ne hE'_upp
        have hT₁_le : (T₁.ncard : ℝ) ≤ 8 * (q : ℝ) ^ k := by
          exact_mod_cast (Set.ncard_le_ncard hT₁_sub10).trans hquot_le
        have hT_le40 : (T.ncard : ℝ) ≤ ((40 * q ^ k : ℕ) : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_le.mp hT_le40

/-- **Theorem 1.1** (interval-membership form): let $k \in \{1, 2, \dots, d - 1\}$
(`k ∈ Finset.Icc 1 (d - 1)`) and $E \subseteq \mathbb{F}_q^d$ with
$q^{k-1} \le |E| \le 100^{-1} q^k$. Then
$\#\{y \in \mathbb{F}_q^d : |\pi^y(E)| \le 50^{-1} |E|\} \le 40 q^k$. -/
theorem ncard_radialProj_le_fifty_inv_le_of_mem_Icc_fin {F : Type*} [Field F] [Fintype F]
    {d k : ℕ} (hk : k ∈ Finset.Icc 1 (d - 1)) (E : Set (Fin d → F))
    (hE_low : Fintype.card F ^ (k - 1) ≤ E.ncard)
    (hE_upp : (E.ncard : ℝ) ≤ 100⁻¹ * (Fintype.card F : ℝ) ^ k) :
    {y : Fin d → F |
        ((radialProj F y E).ncard : ℝ) ≤ 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
      40 * Fintype.card F ^ k := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkd⟩
  exact ncard_radialProj_le_fifty_inv_le_fin hk1 hkd E hE_low hE_upp

end MainTheoremV2

section FullRangeStrengthening

private lemma eq_empty_radialProj_lt_fifty_inv {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {E : Set V} (hE2 : 2 ≤ E.ncard)
    (h : E.ncard ≤ 50 ∨ Fintype.card F ≤ 50) :
    {y : V | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)} = ∅ := by
  have : Finite V := Module.finite_of_finite F
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  rcases h with hE50 | hq50
  · have h1 : (1 : ℝ) ≤ ((radialProj F y E).ncard : ℝ) :=
      Nat.one_le_cast.mpr (one_le_ncard_radialProj_of_two_le_ncard F y hE2)
    have hE50_real : (E.ncard : ℝ) ≤ 50 := by exact_mod_cast hE50
    linarith
  · have hdeg := ncard_diff_singleton_le_mul_ncard_radialProj F y E
    have hdiff_add : E.ncard ≤ (E \ {y}).ncard + 1 := by
      by_cases hyE : y ∈ E
      · exact (Set.ncard_sdiff_singleton_add_one hyE (Set.toFinite E)).ge
      · rw [Set.sdiff_singleton_eq_self hyE]
        omega
    have h1 : 1 ≤ (radialProj F y E).ncard := one_le_ncard_radialProj_of_two_le_ncard F y hE2
    have hq49 :
        (Fintype.card F - 1) * (radialProj F y E).ncard ≤ 49 * (radialProj F y E).ncard :=
      Nat.mul_le_mul_right _ (by omega)
    have h50_real : (E.ncard : ℝ) ≤ 50 * ((radialProj F y E).ncard : ℝ) := by
      exact_mod_cast (by omega : E.ncard ≤ 50 * (radialProj F y E).ncard)
    linarith

/-- Over a finite field $F$ of cardinality $q = |F| \ge 51$, for any $k \ge 1$ and any subset
$A \subseteq F^{k+1}$ (`Fin (k + 1) → F`) satisfying $48 \le |A| \le q^k$, at most $3 q^k$ centers
$w \in F^{k+1}$ satisfy $|\pi^w(A)| < 46^{-1} |A|$. -/
theorem ncard_radialProj_lt_fortySix_inv_le_codim_one_fin {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk1 : 1 ≤ k) (hq : 51 ≤ Fintype.card F) (A : Set (Fin (k + 1) → F))
    (hA_low : 48 ≤ A.ncard) (hA_high : A.ncard ≤ Fintype.card F ^ k) :
    {w : Fin (k + 1) → F |
        ((radialProj F w A).ncard : ℝ) < 46⁻¹ * (A.ncard : ℝ)}.ncard ≤
      3 * Fintype.card F ^ k :=
  ncard_radialProj_lt_fortySix_inv_le hk1 (Module.finrank_fin_fun F) hq A hA_low hA_high

/-- Codimension-$1$ strict-threshold radial projection bound on `Fin (k + 1) → F`: over any finite
field $F$ of cardinality $q = |F|$, for $k \ge 1$ and any subset $E \subseteq F^{k+1}$ satisfying
$q^{k-1} < |E| \le q^k$, at most $10 q^k$ centers $y \in F^{k+1}$ satisfy
$|\pi^y(E)| < 50^{-1} |E|$. -/
theorem ncard_radialProj_lt_fifty_inv_le_codim_one_fin {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk1 : 1 ≤ k) (E : Set (Fin (k + 1) → F))
    (hE_gt : Fintype.card F ^ (k - 1) < E.ncard)
    (hE_le : E.ncard ≤ Fintype.card F ^ k) :
    {y : Fin (k + 1) → F |
        ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
      10 * Fintype.card F ^ k := by
  have hqk1 : 1 ≤ Fintype.card F ^ (k - 1) := Nat.one_le_pow (k - 1) _ Fintype.card_pos
  have hE2 : 2 ≤ E.ncard := by omega
  by_cases htriv : E.ncard ≤ 50 ∨ Fintype.card F ≤ 50
  · rw [eq_empty_radialProj_lt_fifty_inv hE2 htriv, Set.ncard_empty]
    exact Nat.zero_le _
  · push Not at htriv
    obtain ⟨hE51, hq51⟩ := htriv
    have hsub :
        {y : Fin (k + 1) → F | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)} ⊆
          {w : Fin (k + 1) → F | ((radialProj F w E).ncard : ℝ) < 46⁻¹ * (E.ncard : ℝ)} := by
      intro y hy
      rw [Set.mem_ofPred_eq] at hy ⊢
      have hE_nonneg : (0 : ℝ) ≤ (E.ncard : ℝ) := Nat.cast_nonneg _
      linarith
    have hcodim := ncard_radialProj_lt_fortySix_inv_le_codim_one_fin hk1 hq51 E (by omega) hE_le
    exact (Set.ncard_le_ncard hsub).trans (hcodim.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Over any finite field $F$ of cardinality $q = |F|$, if $1 \le k$ and $E \subseteq F^d$
(`Fin d → F`) satisfies $|E| \le 5 q^{k-1}$, then the strict $50^{-1}$-exceptional set has
cardinality at most $q^k / 2$. -/
theorem ncard_radialProj_lt_fifty_inv_le_half_pow_of_le_five_mul {F : Type*} [Field F]
    [Fintype F] {d k : ℕ} (hk1 : 1 ≤ k) (E : Set (Fin d → F))
    (hE : E.ncard ≤ 5 * Fintype.card F ^ (k - 1)) :
    ({y : Fin d → F |
        ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}.ncard : ℝ) ≤
      (Fintype.card F : ℝ) ^ k / 2 := by
  let T : Set (Fin d → F) :=
    {y : Fin d → F | ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}
  set q := Fintype.card F with hq_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqk_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ k := pow_nonneg hq_pos.le k
  rcases eq_or_ne E.ncard 0 with hE0 | hE_ne0
  · have hemp : T = ∅ := by
      ext y
      simp only [T, Set.mem_ofPred_eq, hE0, Nat.cast_zero, mul_zero, Set.mem_empty_iff_false,
        iff_false, not_lt]
      exact Nat.cast_nonneg _
    change (T.ncard : ℝ) ≤ _
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    linarith
  · rcases eq_or_ne E.ncard 1 with hE1 | hE_ne1
    · obtain ⟨x₀, rfl⟩ := Set.ncard_eq_one.mp hE1
      have hT_sub : T ⊆ {x₀} := by
        intro y hy
        rw [Set.mem_singleton_iff]
        by_contra hy_ne
        have hmem :
            affineSpan F ({y, x₀} : Set (Fin d → F)) ∈ radialProj F y ({x₀} : Set (Fin d → F)) :=
          mem_radialProj_iff.mpr ⟨x₀, rfl, Ne.symm hy_ne, rfl⟩
        have hfin : (radialProj F y ({x₀} : Set (Fin d → F))).Finite := Set.toFinite _
        have hpos : 1 ≤ (radialProj F y ({x₀} : Set (Fin d → F))).ncard :=
          (Set.ncard_pos hfin).mpr ⟨_, hmem⟩
        have h1_real : (1 : ℝ) ≤ ((radialProj F y ({x₀} : Set (Fin d → F))).ncard : ℝ) :=
          Nat.one_le_cast.mpr hpos
        have hy' : ((radialProj F y ({x₀} : Set (Fin d → F))).ncard : ℝ) <
            50⁻¹ * (({x₀} : Set (Fin d → F)).ncard : ℝ) := hy
        rw [Set.ncard_singleton, Nat.cast_one] at hy'
        linarith
      have hT_le1 : (T.ncard : ℝ) ≤ 1 := by
        exact_mod_cast (Set.ncard_le_ncard hT_sub).trans_eq (Set.ncard_singleton x₀)
      have hqk_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ k := by
        have hnat : 2 ≤ q ^ k :=
          calc 2 ≤ q ^ 1 := by rw [pow_one]; exact hq2
            _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1
        exact_mod_cast hnat
      change (T.ncard : ℝ) ≤ _
      linarith
    · have hE2 : 2 ≤ E.ncard := by omega
      rcases le_or_gt E.ncard 50 with hE50 | hE51
      · have hemp : T = ∅ := eq_empty_radialProj_lt_fifty_inv hE2 (Or.inl hE50)
        change (T.ncard : ℝ) ≤ _
        rw [hemp, Set.ncard_empty, Nat.cast_zero]
        linarith
      · have hE_gt50 : (50 : ℝ) < (E.ncard : ℝ) := by exact_mod_cast hE51
        have hweak := ncard_radialProj_lt_inv_mul_lt (F := F) E (C := 50) (by norm_num) hE_gt50
        change (T.ncard : ℝ) < _ at hweak
        rw [(by norm_num : (50 - 1 : ℝ)⁻¹ = 49⁻¹), ← hq_def] at hweak
        have hE_real : (E.ncard : ℝ) ≤ 5 * (q : ℝ) ^ (k - 1) := by exact_mod_cast hE
        have hq_pow : (q : ℝ) * (q : ℝ) ^ (k - 1) = (q : ℝ) ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
        have hprod : 49⁻¹ * (q : ℝ) * (E.ncard : ℝ) ≤ (5 / 49 : ℝ) * (q : ℝ) ^ k := by
          calc 49⁻¹ * (q : ℝ) * (E.ncard : ℝ)
              ≤ 49⁻¹ * (q : ℝ) * (5 * (q : ℝ) ^ (k - 1)) :=
                mul_le_mul_of_nonneg_left hE_real (by positivity)
            _ = (5 / 49 : ℝ) * ((q : ℝ) * (q : ℝ) ^ (k - 1)) := by ring
            _ = (5 / 49 : ℝ) * (q : ℝ) ^ k := by rw [hq_pow]
        change (T.ncard : ℝ) ≤ _
        linarith

/-- Full-range strict-threshold radial projection bound on `Fin d → F`: over any finite field $F$
of cardinality $q = |F|$, for $1 \le k \le d - 1$ and any subset $E \subseteq F^d$ satisfying
$q^{k-1} < |E| \le q^k$, at most $10 q^k$ centers $y \in F^d$ satisfy $|\pi^y(E)| < 50^{-1} |E|$. -/
theorem ncard_radialProj_lt_fifty_inv_le_fin {F : Type*} [Field F] [Fintype F]
    {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1) (E : Set (Fin d → F))
    (hE_gt : Fintype.card F ^ (k - 1) < E.ncard)
    (hE_le : E.ncard ≤ Fintype.card F ^ k) :
    {y : Fin d → F |
        ((radialProj F y E).ncard : ℝ) < 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
      10 * Fintype.card F ^ k := by
  have hfin : Module.finrank F (Fin d → F) = d := Module.finrank_fin_fun F
  exact ncard_radialProj_lt_fifty_inv_le hk1 (hfin.symm ▸ hkd) E hE_gt hE_le

end FullRangeStrengthening

section TightnessAndWitnesses

/-- **Affine $k$-plane upper bound and constant-factor tightness** (`arXiv:2311.05127v2`,
Section 1): if $\Lambda \subseteq F^d$ is a nonempty affine $k$-plane ($1 \le k$) and
$E \subseteq \Lambda$ has cardinality $|E| \ge q^{k-1}$, then for every $y \in \Lambda$ we have
$|\pi^y(E)| \le \binom{k}{1}_q < 2 |E|$, and at least $q^k$ centers $y \in F^d$ satisfy
$|\pi^y(E)| \le \binom{k}{1}_q$. -/
theorem ncard_radialProj_affineSubspace_lt_two_mul_fin {F : Type*} [Field F] [Fintype F]
    {d k : ℕ} (hk1 : 1 ≤ k) {Λ : AffineSubspace F (Fin d → F)}
    (hΛ : (Λ : Set (Fin d → F)).Nonempty) (hdim : Module.finrank F Λ.direction = k)
    {E : Set (Fin d → F)} (hE : E ⊆ (Λ : Set (Fin d → F)))
    (hE_low : Fintype.card F ^ (k - 1) ≤ E.ncard) :
    (∀ y ∈ Λ,
      (radialProj F y E).ncard ≤ qBinom (Fintype.card F) k 1 ∧
        ((radialProj F y E).ncard : ℝ) < 2 * (E.ncard : ℝ)) ∧
      Fintype.card F ^ k ≤
        {y : Fin d → F | (radialProj F y E).ncard ≤ qBinom (Fintype.card F) k 1}.ncard := by
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hfrac_le : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hE_low_real : (q : ℝ) ^ (k - 1) ≤ (E.ncard : ℝ) := by exact_mod_cast hE_low
  have hqk1_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (k - 1) := pow_nonneg (Nat.cast_nonneg q) (k - 1)
  have hpt : ∀ y ∈ Λ,
      (radialProj F y E).ncard ≤ qBinom q k 1 ∧
        ((radialProj F y E).ncard : ℝ) < 2 * (E.ncard : ℝ) := by
    intro y hy
    refine ⟨ncard_radialProj_le_qBinom_fin hE hy hdim, ?_⟩
    have hlt := ncard_radialProj_lt_div_mul_pow_fin hk1 hE hy hdim
    have hstep : ((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ (k - 1) ≤ 2 * (q : ℝ) ^ (k - 1) :=
      mul_le_mul_of_nonneg_right hfrac_le hqk1_nonneg
    linarith
  have hΛ_card : (Λ : Set (Fin d → F)).ncard = q ^ k := by
    change Nat.card Λ = q ^ k
    rw [AffineSubspace.card_eq_pow_finrank_direction hΛ, hdim]
  refine ⟨hpt, hΛ_card ▸ Set.ncard_le_ncard fun y hy ↦ (hpt y hy).1⟩

/-- Concrete intended-domain tightness witness for **Theorem 1.1** (`arXiv:2311.05127v2`) on
`Fin 3 → ZMod 5003` ($q = 5003$, $d = 3$, $k = 1$): a $50$-point subset $E$ of the first
coordinate line satisfies all hypotheses of `ncard_radialProj_le_fifty_inv_le_fin`
($5003^0 \le |E| = 50 \le 100^{-1} \cdot 5003^1$) together with the two-sided tightness sandwich
$5003^1 \le \#\{y \in \mathbb{F}_{5003}^3 : |\pi^y(E)| \le 50^{-1} |E|\} \le 40 \cdot 5003^1$. -/
theorem exists_zmod5003_conjFF_tight_witness :
    ∃ E : Set (Fin 3 → ZMod 5003),
      E.ncard = 50 ∧
      Fintype.card (ZMod 5003) ^ (1 - 1) ≤ E.ncard ∧
      (E.ncard : ℝ) ≤ 100⁻¹ * (Fintype.card (ZMod 5003) : ℝ) ^ 1 ∧
      Fintype.card (ZMod 5003) ^ 1 ≤
        {y : Fin 3 → ZMod 5003 |
          ((radialProj (ZMod 5003) y E).ncard : ℝ) ≤ 50⁻¹ * (E.ncard : ℝ)}.ncard ∧
      {y : Fin 3 → ZMod 5003 |
        ((radialProj (ZMod 5003) y E).ncard : ℝ) ≤ 50⁻¹ * (E.ncard : ℝ)}.ncard ≤
        40 * Fintype.card (ZMod 5003) ^ 1 := by
  have : Fact (Nat.Prime 5003) := ⟨by norm_num⟩
  let f : Fin 50 → (Fin 3 → ZMod 5003) := fun t i ↦ if i = 0 then (t.val : ZMod 5003) else 0
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    have h0 : (t₁.val : ZMod 5003) = (t₂.val : ZMod 5003) := by
      have := congrFun hEq 0
      simpa [f] using this
    have hval := congrArg ZMod.val h0
    have hlt₁ : t₁.val < 5003 := lt_trans t₁.isLt (by omega)
    have hlt₂ : t₂.val < 5003 := lt_trans t₂.isLt (by omega)
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Fin.ext hval
  let E : Set (Fin 3 → ZMod 5003) := Set.range f
  have hE_card : E.ncard = 50 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hE_low : Fintype.card (ZMod 5003) ^ (1 - 1) ≤ E.ncard := by
    rw [hE_card]
    norm_num
  have hE_upp : (E.ncard : ℝ) ≤ 100⁻¹ * (Fintype.card (ZMod 5003) : ℝ) ^ 1 := by
    rw [hE_card, ZMod.card]
    norm_num
  let v₀ : Fin 3 → ZMod 5003 := fun i ↦ if i = 0 then 1 else 0
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v₀] at this
  let Λ : AffineSubspace (ZMod 5003) (Fin 3 → ZMod 5003) :=
    (ZMod 5003 ∙ v₀).toAffineSubspace
  have hΛ_ne : (Λ : Set (Fin 3 → ZMod 5003)).Nonempty := ⟨0, Submodule.zero_mem _⟩
  have hΛ_dir : Module.finrank (ZMod 5003) Λ.direction = 1 := by
    rw [Submodule.toAffineSubspace_direction, finrank_span_singleton hv₀_ne]
  have hE_sub : E ⊆ (Λ : Set (Fin 3 → ZMod 5003)) := by
    rintro _ ⟨t, rfl⟩
    change f t ∈ (ZMod 5003 ∙ v₀)
    refine Submodule.mem_span_singleton.mpr ⟨(t.val : ZMod 5003), ?_⟩
    ext i
    by_cases hi : i = 0 <;> simp [f, v₀, hi]
  have hΛ_card : (Λ : Set (Fin 3 → ZMod 5003)).ncard = Fintype.card (ZMod 5003) ^ 1 := by
    change Nat.card Λ = Fintype.card (ZMod 5003) ^ 1
    rw [AffineSubspace.card_eq_pow_finrank_direction hΛ_ne, hΛ_dir]
  have hlow : Fintype.card (ZMod 5003) ^ 1 ≤
      {y : Fin 3 → ZMod 5003 |
        ((radialProj (ZMod 5003) y E).ncard : ℝ) ≤ 50⁻¹ * (E.ncard : ℝ)}.ncard := by
    rw [← hΛ_card]
    refine Set.ncard_le_ncard fun y hy ↦ ?_
    rw [Set.mem_ofPred_eq, hE_card]
    have hqB : qBinom (Fintype.card (ZMod 5003)) 1 1 = 1 := by
      rw [qBinom_self]
    have hle1 : (radialProj (ZMod 5003) y E).ncard ≤ 1 :=
      hqB ▸ ncard_radialProj_le_qBinom_fin hE_sub hy hΛ_dir
    have hle1_real : ((radialProj (ZMod 5003) y E).ncard : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  have hupp :=
    ncard_radialProj_le_fifty_inv_le_fin (d := 3) (k := 1) (by omega) (by omega) E hE_low hE_upp
  exact ⟨E, hE_card, hE_low, hE_upp, hlow, hupp⟩

/-- **Affine-Subspace Tightness up to Constants on `Fin d → F`**: over any finite field $F$ of
cardinality $q = |F| \ge 51$, for $1 \le k \le d - 1$ and any nonempty $k$-dimensional affine
subspace $\Lambda \subseteq F^d$, the point set $E = \Lambda$ simultaneously satisfies
$q^{k-1} < |E| = q^k$, $|\pi^y(E)| = \binom{k}{1}_q$ at every $y \in \Lambda$, and the two-sided
exceptional-set bounds $q^k \le |\{y \in F^d : |\pi^y(E)| < 50^{-1} |E|\}| \le 10 q^k$. -/
theorem ncard_radialProj_affineSubspace_tight_fin {F : Type*} [Field F] [Fintype F]
    (hq : 51 ≤ Fintype.card F) {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1)
    {Λ : AffineSubspace F (Fin d → F)} (hΛ : (Λ : Set (Fin d → F)).Nonempty)
    (hdim : Module.finrank F Λ.direction = k) :
    Fintype.card F ^ (k - 1) < (Λ : Set (Fin d → F)).ncard ∧
      (Λ : Set (Fin d → F)).ncard = Fintype.card F ^ k ∧
      (∀ y ∈ Λ,
        (radialProj F y (Λ : Set (Fin d → F))).ncard =
          qBinom (Fintype.card F) k 1) ∧
      Fintype.card F ^ k ≤
        {y : Fin d → F |
          ((radialProj F y (Λ : Set (Fin d → F))).ncard : ℝ) <
            50⁻¹ * ((Λ : Set (Fin d → F)).ncard : ℝ)}.ncard ∧
      {y : Fin d → F |
        ((radialProj F y (Λ : Set (Fin d → F))).ncard : ℝ) <
          50⁻¹ * ((Λ : Set (Fin d → F)).ncard : ℝ)}.ncard ≤
        10 * Fintype.card F ^ k := by
  obtain ⟨hcard, hlow⟩ := pow_le_ncard_radialProj_lt_fifty_inv_fin hq hk1 hΛ hdim
  have hgt : Fintype.card F ^ (k - 1) < (Λ : Set (Fin d → F)).ncard := by
    rw [hcard]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hrad : ∀ y ∈ Λ,
      (radialProj F y (Λ : Set (Fin d → F))).ncard =
        qBinom (Fintype.card F) k 1 :=
    fun y hy ↦ ncard_radialProj_self_affineSubspace_fin hy hdim
  have hupp :=
    ncard_radialProj_lt_fifty_inv_le_fin hk1 hkd (Λ : Set (Fin d → F)) hgt hcard.le
  exact ⟨hgt, hcard, hrad, hlow, hupp⟩

/-- Concrete codimension-$1$ witness on `Fin 3 → ZMod 53` ($q = 53$, $d = 3$, $k = 2 = d - 1$):
the $2$-dimensional coordinate plane $E = \{v \in \mathbb{F}_{53}^3 \mid v_2 = 0\}$ satisfies
$53^1 < |E| = 53^2$, $|\pi^y(E)| = 54$ for every $y \in E$, and
$53^2 \le |\{y \in \mathbb{F}_{53}^3 : |\pi^y(E)| < 50^{-1} |E|\}| \le 10 \cdot 53^2$. -/
theorem ncard_radialProj_plane_fin_three_zmod_fifty_three :
    53 ^ 1 < ({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard ∧
      ({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard = 53 ^ 2 ∧
      (∀ y : Fin 3 → ZMod 53, y 2 = 0 →
        (radialProj (ZMod 53) y {v | v 2 = 0}).ncard = 54) ∧
      53 ^ 2 ≤
        {y : Fin 3 → ZMod 53 |
          ((radialProj (ZMod 53) y {v | v 2 = 0}).ncard : ℝ) <
            50⁻¹ * (({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard : ℝ)}.ncard ∧
      {y : Fin 3 → ZMod 53 |
        ((radialProj (ZMod 53) y {v | v 2 = 0}).ncard : ℝ) <
          50⁻¹ * (({v : Fin 3 → ZMod 53 | v 2 = 0} : Set (Fin 3 → ZMod 53)).ncard : ℝ)}.ncard ≤
        10 * 53 ^ 2 := by
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  let K : Submodule (ZMod 53) (Fin 3 → ZMod 53) := LinearMap.ker (LinearMap.proj (2 : Fin 3))
  let Λ : AffineSubspace (ZMod 53) (Fin 3 → ZMod 53) := K.toAffineSubspace
  have hΛ_coe : (Λ : Set (Fin 3 → ZMod 53)) = {v : Fin 3 → ZMod 53 | v 2 = 0} := rfl
  have hK_dim : Module.finrank (ZMod 53) K = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 53) →ₗ[ZMod 53] ZMod 53)
    rw [LinearMap.range_eq_top.mpr (Function.surjective_eval (2 : Fin 3)), finrank_top,
      Module.finrank_self, Module.finrank_fin_fun] at hrn
    change 1 + Module.finrank (ZMod 53) K = 3 at hrn
    omega
  have hΛ_dir : Module.finrank (ZMod 53) Λ.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]
    exact hK_dim
  obtain ⟨hgt, hcard, hrad, hlow, hupp⟩ :=
    ncard_radialProj_affineSubspace_tight_fin (F := ZMod 53) (d := 3) (k := 2)
      (by rw [ZMod.card]; omega) (by omega) (by omega) ⟨0, rfl⟩ hΛ_dir
  rw [hΛ_coe, ZMod.card] at hgt hcard hlow hupp
  have hqB : qBinom (Fintype.card (ZMod 53)) 2 1 = 54 := by
    rw [ZMod.card]
    have hmul := qBinom_one_right_mul_sub_one 53 2
    omega
  refine ⟨hgt, hcard, fun y hy ↦ ?_, hlow, hupp⟩
  exact (hrad y hy).trans hqB

/-- Concrete intermediate-codimension witness on `Fin 4 → ZMod 53` ($q = 53$, $d = 4$, $k = 2$,
with $1 \le k \le d - 2$): the $2$-dimensional coordinate plane
$E = \{v \in \mathbb{F}_{53}^4 \mid v_2 = 0 \land v_3 = 0\}$ satisfies $2 \in \{1, \dots, 4 - 2\}$,
$53^1 < |E| = 53^2$, $|\pi^y(E)| = 54$ for every $y \in E$, and
$53^2 \le |\{y \in \mathbb{F}_{53}^4 : |\pi^y(E)| < 50^{-1} |E|\}| \le 10 \cdot 53^2$. -/
theorem ncard_radialProj_plane_fin_four_zmod_fifty_three :
    2 ∈ Finset.Icc 1 (4 - 2) ∧
      53 ^ 1 < ({v : Fin 4 → ZMod 53 | v 2 = 0 ∧ v 3 = 0} : Set (Fin 4 → ZMod 53)).ncard ∧
      ({v : Fin 4 → ZMod 53 | v 2 = 0 ∧ v 3 = 0} : Set (Fin 4 → ZMod 53)).ncard = 53 ^ 2 ∧
      (∀ y : Fin 4 → ZMod 53, y 2 = 0 ∧ y 3 = 0 →
        (radialProj (ZMod 53) y {v | v 2 = 0 ∧ v 3 = 0}).ncard = 54) ∧
      53 ^ 2 ≤
        {y : Fin 4 → ZMod 53 |
          ((radialProj (ZMod 53) y {v | v 2 = 0 ∧ v 3 = 0}).ncard : ℝ) <
            50⁻¹ * (({v : Fin 4 → ZMod 53 |
              v 2 = 0 ∧ v 3 = 0} : Set (Fin 4 → ZMod 53)).ncard : ℝ)}.ncard ∧
      {y : Fin 4 → ZMod 53 |
        ((radialProj (ZMod 53) y {v | v 2 = 0 ∧ v 3 = 0}).ncard : ℝ) <
          50⁻¹ * (({v : Fin 4 → ZMod 53 |
            v 2 = 0 ∧ v 3 = 0} : Set (Fin 4 → ZMod 53)).ncard : ℝ)}.ncard ≤
        10 * 53 ^ 2 := by
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  let f : (Fin 4 → ZMod 53) →ₗ[ZMod 53] ZMod 53 × ZMod 53 :=
    (LinearMap.proj (2 : Fin 4)).prod (LinearMap.proj (3 : Fin 4))
  let K : Submodule (ZMod 53) (Fin 4 → ZMod 53) := LinearMap.ker f
  let Λ : AffineSubspace (ZMod 53) (Fin 4 → ZMod 53) := K.toAffineSubspace
  have hΛ_coe : (Λ : Set (Fin 4 → ZMod 53)) = {v : Fin 4 → ZMod 53 | v 2 = 0 ∧ v 3 = 0} := by
    ext v
    simp [Λ, K, f]
  have hf_surj : Function.Surjective f := by
    rintro ⟨a, b⟩
    refine ⟨fun i ↦ if i = 2 then a else if i = 3 then b else 0, ?_⟩
    ext <;> simp [f]
  have hK_dim : Module.finrank (ZMod 53) K = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fin_fun] at hrn
    change (1 + 1) + Module.finrank (ZMod 53) K = 4 at hrn
    omega
  have hΛ_dir : Module.finrank (ZMod 53) Λ.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]
    exact hK_dim
  obtain ⟨hgt, hcard, hrad, hlow, hupp⟩ :=
    ncard_radialProj_affineSubspace_tight_fin (F := ZMod 53) (d := 4) (k := 2)
      (by rw [ZMod.card]; omega) (by omega) (by omega) ⟨0, K.zero_mem⟩ hΛ_dir
  have hmem_iff : ∀ y : Fin 4 → ZMod 53, y ∈ Λ ↔ y 2 = 0 ∧ y 3 = 0 := by
    intro y
    change y ∈ (Λ : Set (Fin 4 → ZMod 53)) ↔ _
    rw [hΛ_coe, Set.mem_ofPred_eq]
  rw [hΛ_coe, ZMod.card] at hgt hcard hlow hupp
  have hqB : qBinom (Fintype.card (ZMod 53)) 2 1 = 54 := by
    rw [ZMod.card]
    have hmul := qBinom_one_right_mul_sub_one 53 2
    omega
  refine ⟨by decide, hgt, hcard, fun y hy ↦ ?_, hlow, hupp⟩
  have hyΛ : y ∈ Λ := (hmem_iff y).mpr hy
  have hrad_y := hrad y hyΛ
  rwa [hΛ_coe, hqB] at hrad_y

end TightnessAndWitnesses

end Papers.arxiv_2311_05127
