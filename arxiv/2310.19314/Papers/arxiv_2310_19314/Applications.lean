module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19314.TotallyMinimax

import Papers.arxiv_2310_19314.CountableMinimax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Convergence-Enforcing Families and Matrix Density Separation (Sections 4.1–4.2)

This module formalizes Sections 4.1 and 4.2 of Ron Holzman, *"The minimax property in infinite
two-person win-lose games"* (`arXiv:2310.19314v1`), applying the countable and general minimax
theorems to:

1. **Convergence-enforcing families of finite sets (§4.1)**: uniform summability bounds and
   existence of infinite ascending chains for downward-closed convergence-enforcing families.
2. **Asymptotic densities in infinite binary matrices (§4.2)**: separation of row upper and
   column lower asymptotic densities forces a fully lower-triangular submatrix.

## Main declarations

- `WinLoseGame.Arxiv231019314.IsConvergenceEnforcing`: convergence-enforcing families of finite
  subsets of $\mathbb{N}$.
- `WinLoseGame.Arxiv231019314.exists_tsum_le_of_isConvergenceEnforcing`: uniform summability
  bound for convergence-enforcing families covering $\mathbb{N}$.
- `WinLoseGame.Arxiv231019314.exists_strictMono_chain_of_isConvergenceEnforcing`: ascending chain
  existence for downward-closed convergence-enforcing families.
- `WinLoseGame.Arxiv231019314.cesaroAvg`, `WinLoseGame.Arxiv231019314.upperAsympDensity`,
  `WinLoseGame.Arxiv231019314.lowerAsympDensity`,
  `WinLoseGame.Arxiv231019314.HasSeparatedDensities`: asymptotic densities and separation for
  $\mathbb{N} \times \mathbb{N}$ binary matrices.
- `WinLoseGame.Arxiv231019314.ContainsLowerTriangularSubmatrix`,
  `WinLoseGame.Arxiv231019314.containsLowerTriangularSubmatrix_of_hasSeparatedDensities`:
  separation of row and column asymptotic densities forces a fully lower-triangular submatrix.

## Source correspondence

- `\label{def:41}`: `WinLoseGame.Arxiv231019314.IsConvergenceEnforcing`.
- `\label{pro:42}`:
  `WinLoseGame.Arxiv231019314.exists_tsum_le_of_isConvergenceEnforcing`.
- `\label{thm:43}`: `WinLoseGame.Arxiv231019314.exists_strictMono_chain_of_isConvergenceEnforcing`.
- `\label{def:44}`: `WinLoseGame.Arxiv231019314.HasSeparatedDensities`.
- `\label{thm:45}`:
  `WinLoseGame.Arxiv231019314.containsLowerTriangularSubmatrix_of_hasSeparatedDensities`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal NNReal Topology
open Filter Set

namespace WinLoseGame.Arxiv231019314

/-! ### Shared PMF and payoff helpers -/

private lemma pmf_summable_toReal_app {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_app {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma bddBelow_range_mixedPayoff_right_app {S T : Type*} (G : Game S T) (p : PMF S) :
    BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩

private lemma bddAbove_range_mixedPayoff_left_app {S T : Type*} (G : Game S T) (q : PMF T) :
    BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩

private lemma bddAbove_range_inf_app {S T : Type*} [Nonempty T] (G : Game S T) :
    BddAbove (Set.range fun p : PMF S ↦
      sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right_app G p)
    ⟨pure (Classical.arbitrary T), rfl⟩).trans (G.mixedPayoff_le_one _ _)

private lemma bddBelow_range_sup_app {S T : Type*} [Nonempty S] (G : Game S T) :
    BddBelow (Set.range fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans
    (le_csSup (bddAbove_range_mixedPayoff_left_app G q) ⟨pure (Classical.arbitrary S), rfl⟩)

/-! ### 1. Enforcing the convergence of nonnegative number series (Section 4.1) -/

section ConvergenceEnforcing

/-- A family $\mathcal{F}$ of finite subsets of $\mathbb{N}$ is *convergence enforcing* if every
nonnegative sequence $(a_i)_{i \in \mathbb{N}}$ satisfying $\sum_{i \in A} a_i \le 1$ for all
$A \in \mathcal{F}$ is summable. -/
def IsConvergenceEnforcing (F : Set (Finset ℕ)) : Prop :=
  ∀ a : ℕ → ℝ, (∀ i : ℕ, 0 ≤ a i) → (∀ A ∈ F, ∑ i ∈ A, a i ≤ 1) → Summable a

/-- Definitional unfolding of `IsConvergenceEnforcing`. -/
lemma isConvergenceEnforcing_def (F : Set (Finset ℕ)) :
    IsConvergenceEnforcing F =
      (∀ a : ℕ → ℝ, (∀ i : ℕ, 0 ≤ a i) → (∀ A ∈ F, ∑ i ∈ A, a i ≤ 1) → Summable a) := rfl

/-- Characterization of `IsConvergenceEnforcing`. -/
@[simp, grind =]
theorem isConvergenceEnforcing_iff (F : Set (Finset ℕ)) :
    IsConvergenceEnforcing F ↔
      (∀ a : ℕ → ℝ, (∀ i : ℕ, 0 ≤ a i) → (∀ A ∈ F, ∑ i ∈ A, a i ≤ 1) → Summable a) := Iff.rfl

/-- If $\mathcal{F}$ is a convergence-enforcing family of finite subsets of $\mathbb{N}$ with
$\bigcup \mathcal{F} = \mathbb{N}$, then there exists a uniform constant $C \ge 0$ such that
$\sum_{i \in \mathbb{N}} a_i \le C$ whenever $a_i \ge 0$ and $\sum_{i \in A} a_i \le 1$ for all
$A \in \mathcal{F}$. -/
theorem exists_tsum_le_of_isConvergenceEnforcing (F : Set (Finset ℕ))
    (hcover : (⋃ A ∈ F, (A : Set ℕ)) = Set.univ) (hconv : IsConvergenceEnforcing F) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℕ → ℝ, (∀ i : ℕ, 0 ≤ a i) → (∀ A ∈ F, ∑ i ∈ A, a i ≤ 1) → ∑' i : ℕ, a i ≤ C := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ a : ℕ → ℝ,
      (∀ i : ℕ, 0 ≤ a i) ∧ (∀ A ∈ F, ∑ i ∈ A, a i ≤ 1) ∧ (2 : ℝ) ^ n < ∑' i : ℕ, a i := by
    intro n
    obtain ⟨a, ha0, ha1, hagt⟩ := hno ((2 : ℝ) ^ n) (by positivity)
    exact ⟨a, ha0, ha1, hagt⟩
  choose aSeq ha0 ha1 hagt using hex
  have ha_le1 : ∀ n i : ℕ, aSeq n i ≤ 1 := by
    intro n i
    have hi : i ∈ ⋃ A ∈ F, (A : Set ℕ) := by rw [hcover]; trivial
    rcases Set.mem_iUnion₂.mp hi with ⟨A, hAF, hiA⟩
    exact (Finset.single_le_sum (fun j _ ↦ ha0 n j) (Finset.mem_coe.mp hiA)).trans (ha1 n A hAF)
  have ha_summ : ∀ n : ℕ, Summable (aSeq n) :=
    fun n ↦ hconv (aSeq n) (ha0 n) (ha1 n)
  have hcol_summ : ∀ i : ℕ, Summable fun n : ℕ ↦ aSeq n i / (2 : ℝ) ^ (n + 1) := by
    intro i
    refine (summable_geometric_two' 1).of_nonneg_of_le
      (fun n ↦ div_nonneg (ha0 n i) (by positivity)) (fun n ↦ ?_)
    have hpow : (1 : ℝ) / 2 / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ', div_div]
    rw [hpow]
    exact div_le_div_of_nonneg_right (ha_le1 n i) (by positivity)
  let a : ℕ → ℝ := fun i ↦ ∑' n : ℕ, aSeq n i / (2 : ℝ) ^ (n + 1)
  have ha_i_nonneg : ∀ i : ℕ, 0 ≤ a i :=
    fun i ↦ tsum_nonneg fun n ↦ div_nonneg (ha0 n i) (by positivity)
  have ha_i_bound : ∀ A ∈ F, ∑ i ∈ A, a i ≤ 1 := by
    intro A hAF
    have hswap : (∑ i ∈ A, a i) = ∑' n : ℕ, ∑ i ∈ A, aSeq n i / (2 : ℝ) ^ (n + 1) :=
      (Summable.tsum_finsetSum fun i _ ↦ hcol_summ i).symm
    rw [hswap]
    have hterm_summ : Summable fun n : ℕ ↦ ∑ i ∈ A, aSeq n i / (2 : ℝ) ^ (n + 1) :=
      summable_sum fun i _ ↦ hcol_summ i
    calc ∑' n : ℕ, ∑ i ∈ A, aSeq n i / (2 : ℝ) ^ (n + 1)
        ≤ ∑' n : ℕ, (1 : ℝ) / 2 / (2 : ℝ) ^ n := by
          refine hterm_summ.tsum_le_tsum (fun n ↦ ?_) (summable_geometric_two' 1)
          have hpow : (1 : ℝ) / 2 / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ', div_div]
          rw [hpow, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (ha1 n A hAF) (by positivity)
      _ = 1 := tsum_geometric_two' 1
  have ha_all_summ : Summable a := hconv a ha_i_nonneg ha_i_bound
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ∑' i : ℕ, a i)
  have hM_le : (M : ℝ) * (1 / 2) ≤ ∑' i : ℕ, a i := by
    have h1 : (M : ℝ) * (1 / 2) ≤
        ∑ m ∈ Finset.range M, (∑' i : ℕ, aSeq m i / (2 : ℝ) ^ (m + 1)) := by
      calc (M : ℝ) * (1 / 2)
          = ∑ _m ∈ Finset.range M, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ m ∈ Finset.range M, (∑' i : ℕ, aSeq m i / (2 : ℝ) ^ (m + 1)) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [tsum_div_const]
            have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ (2 : ℝ) m
            rw [hpow, ← div_div]
            have hgt1 : 1 < (∑' i : ℕ, aSeq m i) / (2 : ℝ) ^ m := by
              rw [lt_div_iff₀ (by positivity)]
              simpa using hagt m
            linarith
    have h2 : (∑ m ∈ Finset.range M, ∑' i : ℕ, aSeq m i / (2 : ℝ) ^ (m + 1)) =
        ∑' i : ℕ, ∑ m ∈ Finset.range M, aSeq m i / (2 : ℝ) ^ (m + 1) :=
      (Summable.tsum_finsetSum fun m _ ↦ (ha_summ m).div_const _).symm
    have h3 : (∑' i : ℕ, ∑ m ∈ Finset.range M, aSeq m i / (2 : ℝ) ^ (m + 1)) ≤ ∑' i : ℕ, a i := by
      refine (summable_sum fun m (_ : m ∈ Finset.range M) ↦
        (ha_summ m).div_const _).tsum_le_tsum (fun i ↦ ?_) ha_all_summ
      exact (hcol_summ i).sum_le_tsum (Finset.range M)
        (fun m _ ↦ div_nonneg (ha0 m i) (by positivity))
    linarith
  linarith

/-- Every downward-closed convergence-enforcing family $\mathcal{F}$ of finite subsets of
$\mathbb{N}$ contains an infinite strictly ascending chain
$A_0 \subset A_1 \subset A_2 \subset \cdots$. -/
theorem exists_strictMono_chain_of_isConvergenceEnforcing (F : Set (Finset ℕ))
    (hdown : ∀ ⦃A B : Finset ℕ⦄, A ⊆ B → B ∈ F → A ∈ F)
    (hconv : IsConvergenceEnforcing F) :
    ∃ A : ℕ → Finset ℕ, (∀ n : ℕ, A n ∈ F) ∧ (∀ n : ℕ, A n ⊂ A (n + 1)) := by
  classical
  by_contra hno
  let U : Set ℕ := ⋃ A ∈ F, (A : Set ℕ)
  have hUc_fin : Uᶜ.Finite := by
    by_contra hUc_inf
    have hUc_inf' : Uᶜ.Infinite := hUc_inf
    let emb := hUc_inf'.natEmbedding
    let a : ℕ → ℝ := fun i ↦ if i ∈ Uᶜ then 1 else 0
    have ha0 : ∀ i : ℕ, 0 ≤ a i := fun i ↦ by
      simp only [a]
      split_ifs <;> norm_num
    have ha1 : ∀ A ∈ F, ∑ i ∈ A, a i ≤ 1 := by
      intro A hAF
      have hzero : ∀ i ∈ A, a i = 0 := by
        intro i hiA
        have hiU : i ∈ U := Set.mem_iUnion₂.mpr ⟨A, hAF, Finset.mem_coe.mpr hiA⟩
        simp [a, hiU]
      rw [Finset.sum_eq_zero hzero]
      norm_num
    have hlim := (hconv a ha0 ha1).tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
    have hinj : Function.Injective (fun n : ℕ ↦ (emb n).1) :=
      Subtype.val_injective.comp emb.injective
    have hnot_sub : ¬ (Set.range (fun n : ℕ ↦ (emb n).1) ⊆ (Finset.range N : Set ℕ)) :=
      fun hsub ↦ (Set.infinite_range_of_injective hinj) ((Finset.range N).finite_toSet.subset hsub)
    obtain ⟨_, ⟨n, rfl⟩, hn_not⟩ := Set.not_subset.mp hnot_sub
    have hn_ge : N ≤ (emb n).1 := not_lt.mp (by simpa using hn_not)
    have hdist := hN (emb n).1 hn_ge
    have ha_val : a (emb n).1 = 1 := by
      change (if (emb n).1 ∈ Uᶜ then (1 : ℝ) else 0) = 1
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (emb n).2)
    rw [ha_val, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one] at hdist
    linarith
  have hU_inf : U.Infinite := by
    intro hU_fin
    have huniv : (U ∪ Uᶜ).Finite := hU_fin.union hUc_fin
    rw [Set.union_compl_self] at huniv
    exact Set.infinite_univ huniv
  have : Countable U := inferInstance
  have : Infinite U := hU_inf.to_subtype
  obtain ⟨dU⟩ := nonempty_denumerable_iff.mpr ⟨inferInstance, hU_inf.to_subtype⟩
  let eU : U ≃ ℕ := @Denumerable.eqv U dU
  let embU : ℕ ↪ ℕ := eU.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let F' : Set (Finset ℕ) := {B : Finset ℕ | B.map embU ∈ F}
  have hpre_map : ∀ A ∈ F,
      ((A.preimage Subtype.val Subtype.val_injective.injOn).map eU.toEmbedding).map embU = A := by
    intro A hAF
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_preimage, embU,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨_, ⟨u, huA, rfl⟩, rfl⟩
      simpa using huA
    · intro hxA
      have hxU : x ∈ U := Set.mem_iUnion₂.mpr ⟨A, hAF, Finset.mem_coe.mpr hxA⟩
      exact ⟨eU ⟨x, hxU⟩, ⟨⟨x, hxU⟩, hxA, rfl⟩, by simp⟩
  have hcover' : (⋃ B ∈ F', (B : Set ℕ)) = Set.univ := by
    ext k
    simp only [Set.mem_univ, iff_true]
    have hkU : (eU.symm k).1 ∈ U := (eU.symm k).2
    rcases Set.mem_iUnion₂.mp hkU with ⟨A, hAF, hkA⟩
    let B : Finset ℕ := (A.preimage Subtype.val Subtype.val_injective.injOn).map eU.toEmbedding
    have hBF' : B ∈ F' := by
      change B.map embU ∈ F
      rw [hpre_map A hAF]
      exact hAF
    refine Set.mem_iUnion₂.mpr ⟨B, hBF', Finset.mem_coe.mpr ?_⟩
    simp only [B, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_preimage]
    exact ⟨eU.symm k, Finset.mem_coe.mp hkA, by simp⟩
  have hconv' : IsConvergenceEnforcing F' := by
    intro b hb0 hb1
    let a : ℕ → ℝ := fun i ↦ if hi : i ∈ U then b (eU ⟨i, hi⟩) else 0
    have ha0 : ∀ i : ℕ, 0 ≤ a i := fun i ↦ by
      simp only [a]
      split_ifs
      · exact hb0 _
      · exact le_rfl
    have ha1 : ∀ A ∈ F, ∑ i ∈ A, a i ≤ 1 := by
      intro A hAF
      let B : Finset ℕ := (A.preimage Subtype.val Subtype.val_injective.injOn).map eU.toEmbedding
      have hBF' : B ∈ F' := by
        change B.map embU ∈ F
        rw [hpre_map A hAF]
        exact hAF
      have hsum_eq : ∑ i ∈ A, a i = ∑ k ∈ B, b k := by
        calc ∑ i ∈ A, a i
            = ∑ i ∈ B.map embU, a i := by rw [hpre_map A hAF]
          _ = ∑ k ∈ B, a (embU k) := Finset.sum_map _ _ _
          _ = ∑ k ∈ B, b k := Finset.sum_congr rfl fun k _ ↦ by
              have hkU : (eU.symm k).1 ∈ U := (eU.symm k).2
              simp [a, embU, hkU]
      rw [hsum_eq]
      exact hb1 B hBF'
    have ha_summ := hconv a ha0 ha1
    have hb_eq : b = fun k : ℕ ↦ a (eU.symm k).1 := by
      ext k
      have hkU : (eU.symm k).1 ∈ U := (eU.symm k).2
      simp [a, hkU]
    rw [hb_eq]
    exact ha_summ.comp_injective (Subtype.val_injective.comp eU.symm.injective)
  obtain ⟨C, _, hC⟩ := exists_tsum_le_of_isConvergenceEnforcing F' hcover' hconv'
  have hF'_ne : Nonempty F' := by
    have h0 : (0 : ℕ) ∈ ⋃ B ∈ F', (B : Set ℕ) := by rw [hcover']; trivial
    rcases Set.mem_iUnion₂.mp h0 with ⟨B, hBF', _⟩
    exact ⟨⟨B, hBF'⟩⟩
  have : Countable F' := inferInstance
  let G : Game F' ℕ := ⟨fun B k ↦ if k ∈ B.1 then 1 else 0⟩
  have hfin : ∀ B : F', (G.rowWinSet B).Finite := by
    intro B
    refine B.1.finite_toSet.subset fun k hk ↦ ?_
    rw [G.mem_rowWinSet_iff] at hk
    by_contra hkB
    have hkB' : k ∉ B.1 := fun h ↦ hkB (Finset.mem_coe.mpr h)
    simp only [G, hkB', ↓reduceIte] at hk
    exact absurd hk (by decide)
  have hno_chain : ¬ ∃ D : ℕ → Set ℕ,
      (∀ n : ℕ, D n ∈ G.rowWinDownFamily) ∧ (∀ n : ℕ, D n ⊂ D (n + 1)) := by
    rintro ⟨D, hD_mem, hD_strict⟩
    have hD_ex : ∀ n : ℕ, ∃ B : F', D n ⊆ G.rowWinSet B := fun n ↦
      (G.mem_rowWinDownFamily_iff _).mp (hD_mem n)
    choose B_seq hB_sub using hD_ex
    let D_fin : ℕ → Finset ℕ := fun n ↦ ((hfin (B_seq n)).subset (hB_sub n)).toFinset
    have hD_coe : ∀ n : ℕ, (D_fin n : Set ℕ) = D n :=
      fun n ↦ Set.Finite.coe_toFinset _
    have hD_sub : ∀ n : ℕ, D_fin n ⊆ (B_seq n).1 := by
      intro n k hk
      have hkD : k ∈ D n := by rw [← hD_coe n]; exact Finset.mem_coe.mpr hk
      have hkW := hB_sub n hkD
      rw [G.mem_rowWinSet_iff] at hkW
      by_contra hkB
      have hkB' : k ∉ (B_seq n).1 := fun h ↦ hkB (Finset.mem_coe.mpr h)
      simp only [G, hkB', ↓reduceIte] at hkW
      exact absurd hkW (by decide)
    refine hno ⟨fun n ↦ (D_fin n).map embU, fun n ↦ ?_, fun n ↦ ?_⟩
    · refine hdown (Finset.map_subset_map.mpr (hD_sub n)) ?_
      exact (B_seq n).2
    · have hsub_fin : D_fin n ⊂ D_fin (n + 1) := by
        rw [← Finset.coe_ssubset, hD_coe n, hD_coe (n + 1)]
        exact hD_strict n
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.map_subset_map.mpr hsub_fin.le,
          fun h ↦ hsub_fin.ne (Finset.map_injective embU h)⟩
  have hLNG : G.IsLNGFree :=
    ((ascendingUnionClosed_rowWinDown_tfae G hfin).out 2 3).mp hno_chain
  obtain ⟨_, hu0, _, _, _⟩ := minimax_eq_zero_of_finite_rowWinSet G hfin hLNG
  let ε : ℝ := 1 / (C + 2)
  have hε_pos : 0 < ε := by positivity
  have hu_lt : G.upperValue < ε := by rw [hu0]; exact hε_pos
  rw [G.upperValue_def] at hu_lt
  obtain ⟨_, ⟨q, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hu_lt
  dsimp only at hq_lt
  let b : ℕ → ℝ := fun k ↦ (q k).toReal / ε
  have hb0 : ∀ k : ℕ, 0 ≤ b k := fun k ↦ div_nonneg ENNReal.toReal_nonneg hε_pos.le
  have hb1 : ∀ B ∈ F', ∑ k ∈ B, b k ≤ 1 := by
    intro B hBF'
    have hpay_le : G.mixedPayoff (pure ⟨B, hBF'⟩) q ≤ ε := by
      refine le_trans ?_ hq_lt.le
      exact le_csSup (bddAbove_range_mixedPayoff_left_app G q) ⟨pure ⟨B, hBF'⟩, rfl⟩
    have hsum_eq : ∑ k ∈ B, (q k).toReal = G.mixedPayoff (pure ⟨B, hBF'⟩) q := by
      rw [G.mixedPayoff_pure_left]
      have hsplit : (∑' k : ℕ, (q k).toReal * ((G.payoff ⟨B, hBF'⟩ k).val : ℝ)) =
          ∑ k ∈ B, (q k).toReal * ((G.payoff ⟨B, hBF'⟩ k).val : ℝ) := by
        refine tsum_eq_sum (s := B) fun k hk ↦ ?_
        simp [G, hk]
      rw [hsplit]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [G, hk]
    calc ∑ k ∈ B, b k
        = (∑ k ∈ B, (q k).toReal) / ε := (Finset.sum_div _ _ _).symm
      _ = G.mixedPayoff (pure ⟨B, hBF'⟩) q / ε := by rw [hsum_eq]
      _ ≤ ε / ε := div_le_div_of_nonneg_right hpay_le hε_pos.le
      _ = 1 := div_self hε_pos.ne'
  have hb_le_C := hC b hb0 hb1
  have hb_tsum : ∑' k : ℕ, b k = C + 2 := by
    calc ∑' k : ℕ, b k
        = (∑' k : ℕ, (q k).toReal) / ε := tsum_div_const
      _ = 1 / (1 / (C + 2)) := by rw [pmf_tsum_toReal_app]
      _ = C + 2 := one_div_one_div _
  linarith

end ConvergenceEnforcing

/-! ### 2. Separation of row and column densities in infinite binary matrices (Section 4.2) -/

section MatrixDensities

/-- Cesàro partial average $\frac{1}{n + 1} \sum_{i = 0}^{n} a_i$ of an infinite binary
sequence $\mathbf{a} : \mathbb{N} \to \{0, 1\}$. -/
noncomputable def cesaroAvg (a : ℕ → Fin 2) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), ((a i).val : ℝ)) / ((n : ℝ) + 1)

/-- Definitional unfolding of `cesaroAvg`. -/
lemma cesaroAvg_def (a : ℕ → Fin 2) (n : ℕ) :
    cesaroAvg a n = (∑ i ∈ Finset.range (n + 1), ((a i).val : ℝ)) / ((n : ℝ) + 1) := rfl

private lemma cesaroAvg_nonneg (a : ℕ → Fin 2) (n : ℕ) : 0 ≤ cesaroAvg a n := by
  rw [cesaroAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

private lemma cesaroAvg_le_one (a : ℕ → Fin 2) (n : ℕ) : cesaroAvg a n ≤ 1 := by
  rw [cesaroAvg_def, div_le_one (by positivity)]
  calc ∑ i ∈ Finset.range (n + 1), ((a i).val : ℝ)
      ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by exact_mod_cast Nat.lt_succ_iff.mp (a i).2
    _ = (n : ℝ) + 1 := by simp [Nat.cast_add_one]

/-- Upper asymptotic density $\bar{d}(\mathbf{a}) = \limsup_{n \to \infty} \frac{1}{n+1}
\sum_{i=0}^{n} a_i$ of a binary sequence. -/
noncomputable def upperAsympDensity (a : ℕ → Fin 2) : ℝ :=
  Filter.limsup (cesaroAvg a) Filter.atTop

/-- Definitional unfolding of `upperAsympDensity`. -/
lemma upperAsympDensity_def (a : ℕ → Fin 2) :
    upperAsympDensity a = Filter.limsup (cesaroAvg a) Filter.atTop := rfl

/-- Lower asymptotic density $\underline{d}(\mathbf{a}) = \liminf_{n \to \infty} \frac{1}{n+1}
\sum_{i=0}^{n} a_i$ of a binary sequence. -/
noncomputable def lowerAsympDensity (a : ℕ → Fin 2) : ℝ :=
  Filter.liminf (cesaroAvg a) Filter.atTop

/-- Definitional unfolding of `lowerAsympDensity`. -/
lemma lowerAsympDensity_def (a : ℕ → Fin 2) :
    lowerAsympDensity a = Filter.liminf (cesaroAvg a) Filter.atTop := rfl

private lemma eventually_cesaroAvg_le_of_upperAsympDensity_le {a : ℕ → Fin 2} {α δ : ℝ}
    (h : upperAsympDensity a ≤ α) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, cesaroAvg a n ≤ α + δ := by
  rw [upperAsympDensity_def, Filter.limsup_eq] at h
  have hlt : sInf {b : ℝ | ∀ᶠ n : ℕ in Filter.atTop, cesaroAvg a n ≤ b} < α + δ :=
    lt_of_le_of_lt h (by linarith)
  have hne : {b : ℝ | ∀ᶠ n : ℕ in Filter.atTop, cesaroAvg a n ≤ b}.Nonempty :=
    ⟨1, Filter.Eventually.of_forall fun n ↦ cesaroAvg_le_one a n⟩
  obtain ⟨b, hb_ev, hb_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact hb_ev.mono fun n hn ↦ hn.trans hb_lt.le

private lemma eventually_le_cesaroAvg_of_le_lowerAsympDensity {a : ℕ → Fin 2} {β δ : ℝ}
    (h : β ≤ lowerAsympDensity a) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, β - δ ≤ cesaroAvg a n := by
  rw [lowerAsympDensity_def, Filter.liminf_eq] at h
  have hlt : β - δ < sSup {b : ℝ | ∀ᶠ n : ℕ in Filter.atTop, b ≤ cesaroAvg a n} :=
    lt_of_lt_of_le (by linarith) h
  have hbdd : BddAbove {b : ℝ | ∀ᶠ n : ℕ in Filter.atTop, b ≤ cesaroAvg a n} := by
    refine ⟨1, fun b hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (cesaroAvg_le_one a n)
  obtain ⟨b, hb_ev, hb_gt⟩ := (lt_csSup_iff hbdd
    ⟨0, Filter.Eventually.of_forall fun n ↦ cesaroAvg_nonneg a n⟩).mp hlt
  exact hb_ev.mono fun n hn ↦ hb_gt.le.trans hn

/-- An $\mathbb{N} \times \mathbb{N}$ binary matrix $A$ has *separated* row and column
asymptotic densities if there exist $0 \le \alpha < \beta \le 1$ such that every row has upper
asymptotic density at most $\alpha$ and every column has lower asymptotic density at least
$\beta$. -/
def HasSeparatedDensities (A : ℕ → ℕ → Fin 2) : Prop :=
  ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
    (∀ i : ℕ, upperAsympDensity (fun j ↦ A i j) ≤ α) ∧
    (∀ j : ℕ, β ≤ lowerAsympDensity (fun i ↦ A i j))

/-- Definitional unfolding of `HasSeparatedDensities`. -/
lemma hasSeparatedDensities_def (A : ℕ → ℕ → Fin 2) :
    HasSeparatedDensities A =
      (∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
        (∀ i : ℕ, upperAsympDensity (fun j ↦ A i j) ≤ α) ∧
        (∀ j : ℕ, β ≤ lowerAsympDensity (fun i ↦ A i j))) := rfl

/-- An $\mathbb{N} \times \mathbb{N}$ binary matrix $A$ *contains a fully lower-triangular
submatrix* if some subgame of the win-lose game $G_A = (\mathbb{N}, \mathbb{N}, A)$ is isomorphic
to the larger number game. -/
def ContainsLowerTriangularSubmatrix (A : ℕ → ℕ → Fin 2) : Prop :=
  ∃ (S' T' : Set ℕ), Nonempty (Game.Iso ((Game.mk A).subgame S' T') largerNumberGame)

/-- Definitional unfolding of `ContainsLowerTriangularSubmatrix`. -/
lemma containsLowerTriangularSubmatrix_def (A : ℕ → ℕ → Fin 2) :
    ContainsLowerTriangularSubmatrix A =
      (∃ (S' T' : Set ℕ), Nonempty (Game.Iso ((Game.mk A).subgame S' T') largerNumberGame)) := rfl

/-- Characterization of containing a fully lower-triangular submatrix via injective row and
column index sequences $r, c : \mathbb{N} \to \mathbb{N}$ with $A_{r_i, c_j} = 1 \iff j \le i$. -/
theorem containsLowerTriangularSubmatrix_iff_exists_seq (A : ℕ → ℕ → Fin 2) :
    ContainsLowerTriangularSubmatrix A ↔
      ∃ (r c : ℕ → ℕ), Function.Injective r ∧ Function.Injective c ∧
        ∀ i j : ℕ, A (r i) (c j) = if j ≤ i then 1 else 0 := by
  have hnot_lng : ¬ (Game.mk A).IsLNGFree ↔ ContainsLowerTriangularSubmatrix A := by
    rw [Game.isLNGFree_def, containsLowerTriangularSubmatrix_def]
    push Not
    simp
  rw [← hnot_lng, Game.isLNGFree_iff_not_exists_seq, not_not]
  constructor
  · rintro ⟨r, c, hrc⟩
    have hr : Function.Injective r := by
      intro i₁ i₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hrc i₁ i₂
        have h2 := hrc i₂ i₂
        rw [heq, h2] at h1
        simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h1
        exact absurd h1 (by decide)
      · have h1 := hrc i₂ i₁
        have h2 := hrc i₁ i₁
        rw [← heq, h2] at h1
        simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h1
        exact absurd h1 (by decide)
    have hc : Function.Injective c := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hrc j₁ j₁
        have h2 := hrc j₁ j₂
        rw [← heq, h1] at h2
        simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h2
        exact absurd h2 (by decide)
      · have h1 := hrc j₂ j₂
        have h2 := hrc j₂ j₁
        rw [heq, h1] at h2
        simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h2
        exact absurd h2 (by decide)
    exact ⟨r, c, hr, hc, hrc⟩
  · rintro ⟨r, c, _, _, hrc⟩
    exact ⟨r, c, hrc⟩

private noncomputable def uniformRangePMF (N : ℕ) : PMF ℕ :=
  PMF.ofFinset
    (fun j : ℕ ↦ if j < N + 1 then ENNReal.ofReal (1 / ((N : ℝ) + 1)) else 0)
    (Finset.range (N + 1))
    (by
      have hsum : ∑ j ∈ Finset.range (N + 1),
          (if j < N + 1 then ENNReal.ofReal (1 / ((N : ℝ) + 1)) else 0) =
          ∑ _j ∈ Finset.range (N + 1), ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < N + 1 := Finset.mem_range.mp hj
        simp [hjlt]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add_one]
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [mul_one_div_cancel hpos.ne', ENNReal.ofReal_one])
    (fun j hj ↦ by
      have hge : ¬ (j < N + 1) := by simpa [Finset.mem_range] using hj
      simp [hge])

private lemma uniformRangePMF_toReal (N j : ℕ) :
    (uniformRangePMF N j).toReal = if j < N + 1 then 1 / ((N : ℝ) + 1) else 0 := by
  simp only [uniformRangePMF, PMF.ofFinset_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (by positivity)
  · simp

private lemma mixedPayoff_uniformRangePMF_right (A : ℕ → ℕ → Fin 2) (p : PMF ℕ) (N : ℕ) :
    (Game.mk A).mixedPayoff p (uniformRangePMF N) =
      ∑' i : ℕ, (p i).toReal * cesaroAvg (fun j ↦ A i j) N := by
  rw [(Game.mk A).mixedPayoff_eq_tsum_left]
  refine tsum_congr fun i ↦ ?_
  congr 1
  rw [(Game.mk A).mixedPayoff_pure_left]
  have hsplit : (∑' j : ℕ, (uniformRangePMF N j).toReal * (((Game.mk A).payoff i j).val : ℝ)) =
      ∑ j ∈ Finset.range (N + 1),
        (uniformRangePMF N j).toReal * (((Game.mk A).payoff i j).val : ℝ) := by
    refine tsum_eq_sum (s := Finset.range (N + 1)) fun j hj ↦ ?_
    have hge : ¬ (j < N + 1) := by simpa [Finset.mem_range] using hj
    simp [uniformRangePMF_toReal, hge]
  rw [hsplit, cesaroAvg_def, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < N + 1 := Finset.mem_range.mp hj
  rw [uniformRangePMF_toReal]
  simp only [hjlt, ↓reduceIte, one_div]
  ring

private lemma mixedPayoff_uniformRangePMF_left (A : ℕ → ℕ → Fin 2) (N : ℕ) (q : PMF ℕ) :
    (Game.mk A).mixedPayoff (uniformRangePMF N) q =
      ∑' j : ℕ, (q j).toReal * cesaroAvg (fun i ↦ A i j) N := by
  rw [(Game.mk A).mixedPayoff_eq_tsum_right]
  refine tsum_congr fun j ↦ ?_
  congr 1
  rw [(Game.mk A).mixedPayoff_pure_right]
  have hsplit : (∑' i : ℕ, (uniformRangePMF N i).toReal * (((Game.mk A).payoff i j).val : ℝ)) =
      ∑ i ∈ Finset.range (N + 1),
        (uniformRangePMF N i).toReal * (((Game.mk A).payoff i j).val : ℝ) := by
    refine tsum_eq_sum (s := Finset.range (N + 1)) fun i hi ↦ ?_
    have hge : ¬ (i < N + 1) := by simpa [Finset.mem_range] using hi
    simp [uniformRangePMF_toReal, hge]
  rw [hsplit, cesaroAvg_def, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hilt : i < N + 1 := Finset.mem_range.mp hi
  rw [uniformRangePMF_toReal]
  simp only [hilt, ↓reduceIte, one_div]
  ring

private lemma tsum_split_range_real (k : ℕ) (g : ℕ → ℝ) (hg : Summable g) :
    (∑' i : ℕ, g i) = (∑ i ∈ Finset.range k, g i) +
      (∑' i : ℕ, if i ∈ Finset.range k then 0 else g i) := by
  have h1 : (∑' i : ℕ, if i ∈ Finset.range k then g i else 0) +
      (∑' i : ℕ, if i ∈ Finset.range k then 0 else g i) = ∑' i : ℕ, g i := by
    rw [← Summable.tsum_add]
    · refine tsum_congr fun i ↦ ?_
      split_ifs <;> ring
    · exact (hg.indicator (Finset.range k : Set ℕ)).congr fun i ↦ by
        simp only [Set.indicator_apply, Finset.mem_coe]
    · exact (hg.indicator (Finset.range k : Set ℕ)ᶜ).congr fun i ↦ by
        simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, ite_not]
  have h2 : (∑' i : ℕ, if i ∈ Finset.range k then g i else 0) = ∑ i ∈ Finset.range k, g i := by
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left_iff]
      exact fun hni ↦ False.elim (hni hi)
    · intro i hi
      rw [ite_eq_right_iff]
      exact fun hyi ↦ False.elim (hi hyi)
  rw [← h1, h2]

/-- If an $\mathbb{N} \times \mathbb{N}$ binary matrix $A$ has separated row upper and column
lower asymptotic densities, then $A$ contains a fully lower-triangular submatrix. -/
theorem containsLowerTriangularSubmatrix_of_hasSeparatedDensities (A : ℕ → ℕ → Fin 2)
    (hsep : HasSeparatedDensities A) :
    ContainsLowerTriangularSubmatrix A := by
  classical
  rcases hsep with ⟨α, β, hα0, hαβ, hβ1, hrow, hcol⟩
  by_contra hno
  have hLNG : (Game.mk A).IsLNGFree := by
    rw [Game.isLNGFree_def]
    intro S' T'
    refine ⟨fun e ↦ hno ⟨S', T', ⟨e⟩⟩⟩
  have hmin : (Game.mk A).HasMinimaxProperty := hasMinimaxProperty_of_isLNGFree (Game.mk A) hLNG
  have hlow_le : (Game.mk A).lowerValue ≤ α := by
    rw [Game.lowerValue_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsum : HasSum (fun i : ℕ ↦ (p i).toReal) 1 := by
      rw [← pmf_tsum_toReal_app p]
      exact (pmf_summable_toReal_app p).hasSum
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat (ε / 2) (half_pos hε)
    have hk_gt : 1 - ε / 2 < ∑ i ∈ Finset.range k, (p i).toReal := by
      have hd := hk k le_rfl
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hev_i : ∀ i : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, cesaroAvg (fun j ↦ A i j) n ≤ α + ε / 4 := by
      intro i
      exact Filter.eventually_atTop.mp
        (eventually_cesaroAvg_le_of_upperAsympDensity_le (hrow i) (by linarith))
    choose N_i hN_i using hev_i
    let N : ℕ := (Finset.range k).sup N_i
    have hpay : (Game.mk A).mixedPayoff p (uniformRangePMF N) ≤ α + ε := by
      rw [mixedPayoff_uniformRangePMF_right]
      have hterm_summ : Summable fun i : ℕ ↦ (p i).toReal * cesaroAvg (fun j ↦ A i j) N :=
        (pmf_summable_toReal_app p).of_nonneg_of_le
          (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (cesaroAvg_nonneg _ N))
          (fun i ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (cesaroAvg_le_one _ N))
      rw [tsum_split_range_real k _ hterm_summ]
      have hpart1 : (∑ i ∈ Finset.range k, (p i).toReal * cesaroAvg (fun j ↦ A i j) N) ≤
          α + ε / 4 := by
        calc ∑ i ∈ Finset.range k, (p i).toReal * cesaroAvg (fun j ↦ A i j) N
            ≤ ∑ i ∈ Finset.range k, (p i).toReal * (α + ε / 4) := by
              refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              exact hN_i i N (Finset.le_sup hi)
          _ = (∑ i ∈ Finset.range k, (p i).toReal) * (α + ε / 4) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (α + ε / 4) := by
              have hle1 : ∑ i ∈ Finset.range k, (p i).toReal ≤ 1 := by
                rw [← pmf_tsum_toReal_app p]
                exact (pmf_summable_toReal_app p).sum_le_tsum (Finset.range k)
                  (fun _ _ ↦ ENNReal.toReal_nonneg)
              exact mul_le_mul_of_nonneg_right hle1 (by linarith)
          _ = α + ε / 4 := one_mul _
      have hpart2 : (∑' i : ℕ, if i ∈ Finset.range k then 0 else
            (p i).toReal * cesaroAvg (fun j ↦ A i j) N) ≤ ε / 2 := by
        have hsum_c1 : Summable fun i : ℕ ↦ if i ∈ Finset.range k then 0 else
            (p i).toReal * cesaroAvg (fun j ↦ A i j) N :=
          (pmf_summable_toReal_app p).of_nonneg_of_le
            (fun i ↦ by
              by_cases hi : i ∈ Finset.range k
              · simp [hi]
              · simp only [hi, ↓reduceIte]
                exact mul_nonneg ENNReal.toReal_nonneg (cesaroAvg_nonneg _ N))
            (fun i ↦ by
              by_cases hi : i ∈ Finset.range k
              · simp [hi]
              · simp only [hi, ↓reduceIte]
                exact mul_le_of_le_one_right ENNReal.toReal_nonneg (cesaroAvg_le_one _ N))
        have hsum_c2 : Summable fun i : ℕ ↦ if i ∈ Finset.range k then 0 else (p i).toReal :=
          (pmf_summable_toReal_app p).of_nonneg_of_le
            (fun i ↦ by by_cases hi : i ∈ Finset.range k <;> simp [hi])
            (fun i ↦ by by_cases hi : i ∈ Finset.range k <;> simp [hi])
        have hsp := tsum_split_range_real k (fun i : ℕ ↦ (p i).toReal) (pmf_summable_toReal_app p)
        rw [pmf_tsum_toReal_app] at hsp
        calc (∑' i : ℕ, if i ∈ Finset.range k then 0 else
              (p i).toReal * cesaroAvg (fun j ↦ A i j) N)
            ≤ ∑' i : ℕ, if i ∈ Finset.range k then 0 else (p i).toReal :=
              hsum_c1.tsum_le_tsum (fun i ↦ by
                by_cases hi : i ∈ Finset.range k
                · simp [hi]
                · simp only [hi, ↓reduceIte]
                  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (cesaroAvg_le_one _ N)) hsum_c2
          _ = 1 - ∑ i ∈ Finset.range k, (p i).toReal := by linarith
          _ ≤ ε / 2 := by linarith
      linarith
    exact (csInf_le (bddBelow_range_mixedPayoff_right_app (Game.mk A) p)
      ⟨uniformRangePMF N, rfl⟩).trans hpay
  have hup_ge : β ≤ (Game.mk A).upperValue := by
    rw [Game.upperValue_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hβ_pos : 0 < β := lt_of_le_of_lt hα0 hαβ
    let δ : ℝ := min ε (β / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hβ_pos)
    have hδ_le_ε : δ ≤ ε := min_le_left _ _
    have hδ_le_β : δ ≤ β / 2 := min_le_right _ _
    have hsum : HasSum (fun j : ℕ ↦ (q j).toReal) 1 := by
      rw [← pmf_tsum_toReal_app q]
      exact (pmf_summable_toReal_app q).hasSum
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat (δ / 2) (half_pos hδ)
    have hk_gt : 1 - δ / 2 < ∑ j ∈ Finset.range k, (q j).toReal := by
      have hd := hk k le_rfl
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hev_j : ∀ j : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, β - δ / 4 ≤ cesaroAvg (fun i ↦ A i j) n := by
      intro j
      exact Filter.eventually_atTop.mp
        (eventually_le_cesaroAvg_of_le_lowerAsympDensity (hcol j) (by linarith))
    choose N_j hN_j using hev_j
    let N : ℕ := (Finset.range k).sup N_j
    have hpay : β ≤ (Game.mk A).mixedPayoff (uniformRangePMF N) q + ε := by
      rw [mixedPayoff_uniformRangePMF_left]
      have hterm_summ : Summable fun j : ℕ ↦ (q j).toReal * cesaroAvg (fun i ↦ A i j) N :=
        (pmf_summable_toReal_app q).of_nonneg_of_le
          (fun j ↦ mul_nonneg ENNReal.toReal_nonneg (cesaroAvg_nonneg _ N))
          (fun j ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (cesaroAvg_le_one _ N))
      rw [tsum_split_range_real k _ hterm_summ]
      have hpart2_nonneg : 0 ≤ ∑' j : ℕ, if j ∈ Finset.range k then 0 else
          (q j).toReal * cesaroAvg (fun i ↦ A i j) N :=
        tsum_nonneg fun j ↦ by
          by_cases hj : j ∈ Finset.range k
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg (cesaroAvg_nonneg _ N)
      have hpart1 : (∑ j ∈ Finset.range k, (q j).toReal) * (β - δ / 4) ≤
          ∑ j ∈ Finset.range k, (q j).toReal * cesaroAvg (fun i ↦ A i j) N := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact hN_j j N (Finset.le_sup hj)
      have hprod : β - δ ≤ (∑ j ∈ Finset.range k, (q j).toReal) * (β - δ / 4) := by
        have hβ_sub : 0 ≤ β - δ / 4 := by linarith
        calc β - δ
            ≤ (1 - δ / 2) * (β - δ / 4) := by nlinarith [sq_nonneg δ]
          _ ≤ (∑ j ∈ Finset.range k, (q j).toReal) * (β - δ / 4) :=
              mul_le_mul_of_nonneg_right hk_gt.le hβ_sub
      linarith
    have hle_sup := le_csSup (bddAbove_range_mixedPayoff_left_app (Game.mk A) q)
      ⟨uniformRangePMF N, rfl⟩
    linarith
  rw [Game.hasMinimaxProperty_def] at hmin
  linarith

end MatrixDensities

end WinLoseGame.Arxiv231019314
