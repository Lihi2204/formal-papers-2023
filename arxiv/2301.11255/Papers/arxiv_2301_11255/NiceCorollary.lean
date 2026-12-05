module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs

import Papers.arxiv_2301_11255.PeriodicDecomp
import Papers.arxiv_2301_11255.PolynomialWeyl
import Papers.arxiv_2301_11255.WeylAction

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Order.Bornology

/-!
# Bounded Periodic Decompositions and Partitions into $(d - 1)$-Periodic Sets

Formalizes Section 6 (Lemma 6.1 and Theorem 1.10, together with the source erratum counterexample
and sharp repairs) of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint
co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255`, Discrete Analysis 2024:13) under standard Lean
axioms.

## Main declarations

- **Lemma 6.1**: `finiteIndex_stabilizer_of_sum_bounded`
  (FG abelian group form) and `piecewise_periodic_strt_1` ($\mathbb{Z}^d$ form).
- **Theorem 1.10 erratum and repairs**:
  `not_literal_nice_corollary`, `nice_corollary_exists_nonperiodic_merged_piece`,
  `nice_corollary_of_pairwise_sup_finiteIndex`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255`):
- Section 1 (`\label{thm:nice_corollary}`, lines 326–329);
- Section 6 (`\label{lem:piecewise_periodic_strt_1}` and proof of `\label{thm:nice_corollary}`,
  lines 1122–1146).

## Formalization Notes

- **Theorem 1.10 (`\label{thm:nice_corollary}`, lines 326–329, 1140–1143)**: The literal claim
  asserts that if $\mathbb{Z}^d = \biguplus_{j=1}^r A_j$ is a partition into $(d - 1)$-periodic
  sets not all $d$-periodic, then all $A_j$ share a rank-$(d - 1)$ period subgroup. Merging
  commensurable pieces at line 1141 makes Lemma 6.1 yield $d$-periodicity of the *merged* blocks,
  not the original $A_j$. On $\mathbb{Z}^2$, $A_0 = \{x_0 - x_1 = 0\}$,
  $A_1 = \{2 \mid x_0 + x_1,\ x_0 - x_1 \ne 0\}$, $A_2 = \{x_0 + x_1 = 1\}$,
  $A_3 = \{2 \nmid x_0 + x_1,\ x_0 + x_1 \ne 1\}$ is a counterexample
  (`not_literal_nice_corollary`). Two sharp repairs hold: either all $A_j$ share a rank-$(d - 1)$
  period subgroup or the partition coarsens into $m' \ge 2$ disjoint $d$-periodic blocks each
  formed from pieces sharing a rank-$(d - 1)$ period subgroup
  (`nice_corollary_exists_nonperiodic_merged_piece`); and pairwise finite-index stabilizer sums
  force every $A_j$ to be $d$-periodic (`nice_corollary_of_pairwise_sup_finiteIndex`).
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

section Lemma61AndNiceCorollary

private theorem finiteIndex_funcStabilizer_one {G : Type*} [AddCommGroup G] :
    (funcStabilizer (1 : G → ℝ)).FiniteIndex := by
  rw [show funcStabilizer (1 : G → ℝ) = ⊤ by ext v; simp]; infer_instance

private theorem isBounded_range_finset_sum_real {Γ ι : Type*} (s : Finset ι) {f : ι → Γ → ℝ}
    (hf : ∀ i ∈ s, Bornology.IsBounded (Set.range (f i))) :
    Bornology.IsBounded (Set.range fun x : Γ ↦ ∑ i ∈ s, f i x) := by
  classical
  choose L hL using fun i : s ↦ (hf i.1 i.2).bddBelow
  choose U hU using fun i : s ↦ (hf i.1 i.2).bddAbove
  refine (Metric.isBounded_Icc (∑ i : s, L i) (∑ i : s, U i)).subset ?_
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_Icc]; rw [← Finset.sum_attach s (fun i ↦ f i x)]
  exact ⟨Finset.sum_le_sum fun i _ ↦ hL i ⟨x, rfl⟩, Finset.sum_le_sum fun i _ ↦ hU i ⟨x, rfl⟩⟩

/-- On an abelian group `Γ`, if bounded real functions `fs : Fin r → Γ → ℝ` sum to `f`,
`funcStabilizer f` has finite index in `Γ`, and
`funcStabilizer (fs i) ⊔ funcStabilizer (fs j)` has finite index for all `i < j`, then every
`funcStabilizer (fs j)` has finite index in `Γ`. -/
theorem finiteIndex_stabilizer_of_sum_bounded {Γ : Type*} [AddCommGroup Γ]
    {r : ℕ} {f : Γ → ℝ} {fs : Fin r → Γ → ℝ} (hf_eq : f = ∑ i, fs i)
    (hbdd : ∀ i : Fin r, Bornology.IsBounded (Set.range (fs i)))
    (hpair : ∀ i j : Fin r, i < j → (funcStabilizer (fs i) ⊔ funcStabilizer (fs j)).FiniteIndex)
    (hf_stab : (funcStabilizer f).FiniteIndex) :
    ∀ j : Fin r, (funcStabilizer (fs j)).FiniteIndex := by
  intro j; rcases r with _ | r'
  · exact Fin.elim0 j
  let gs : Fin (r' + 1) → Γ → ℝ := fun i ↦ if i = 0 then fs 0 - f else fs i
  have hgs_sum : ∑ i : Fin (r' + 1), gs i = 0 := by
    rw [Fin.sum_univ_succ,
      Finset.sum_congr rfl (g := fun i : Fin r' ↦ fs i.succ) fun i _ ↦ by simp [gs]]
    simp only [gs, ↓reduceIte]; rw [sub_add_eq_add_sub, ← Fin.sum_univ_succ, ← hf_eq, sub_self]
  have hgs0_stab : funcStabilizer (fs 0) ⊓ funcStabilizer f ≤ funcStabilizer (gs 0) :=
    fun v ⟨hv0, hvf⟩ ↦ mem_funcStabilizer_iff.mpr fun x ↦ by
      simp only [gs, ↓reduceIte, Pi.sub_apply, mem_funcStabilizer_iff.mp hv0 x,
        mem_funcStabilizer_iff.mp hvf x]
  have hgs_pw : ∀ i₁ i₂ : Fin (r' + 1), i₁ < i₂ →
      (funcStabilizer (gs i₁) ⊔ funcStabilizer (gs i₂)).FiniteIndex := fun i₁ i₂ hlt ↦ by
    have hi₂_ne0 : i₂ ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hlt
    have hgs2 : gs i₂ = fs i₂ := by simp [gs, hi₂_ne0]
    by_cases hi₁0 : i₁ = 0
    · subst hi₁0; rw [hgs2]
      have _ := finiteIndex_sup_inf_left (hpair 0 i₂ hlt) hf_stab
      exact AddSubgroup.finiteIndex_of_le (sup_le_sup_right hgs0_stab _)
    · rw [show gs i₁ = fs i₁ by simp [gs, hi₁0], hgs2]; exact hpair i₁ i₂ hlt
  have hL_fi : (stabilizerPairwiseInf gs ⊤).FiniteIndex :=
    finiteIndex_stabilizerPairwiseInf inferInstance hgs_pw
  have hbdd_f : Bornology.IsBounded (Set.range f) :=
    (funext fun x ↦ by rw [hf_eq, Finset.sum_apply] : (fun x ↦ ∑ i, fs i x) = f) ▸
      isBounded_range_finset_sum_real Finset.univ fun i _ ↦ hbdd i
  have hbdd_gs : ∀ i : Fin (r' + 1), Bornology.IsBounded (Set.range (gs i)) := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨L₁, hL₁⟩ := (hbdd 0).bddBelow; obtain ⟨U₁, hU₁⟩ := (hbdd 0).bddAbove
      obtain ⟨L₂, hL₂⟩ := hbdd_f.bddBelow; obtain ⟨U₂, hU₂⟩ := hbdd_f.bddAbove
      refine (Metric.isBounded_Icc (L₁ - U₂) (U₁ - L₂)).subset fun _ ⟨x, hx⟩ ↦ ?_
      rw [← hx]; simp only [gs, ↓reduceIte, Pi.sub_apply, Set.mem_Icc]
      exact ⟨sub_le_sub (hL₁ ⟨x, rfl⟩) (hU₂ ⟨x, rfl⟩), sub_le_sub (hU₁ ⟨x, rfl⟩) (hL₂ ⟨x, rfl⟩)⟩
    · simp only [gs, hi0, ↓reduceIte]; exact hbdd i
  have hgs_per : ∀ i : Fin (r' + 1), stabilizerPairwiseInf gs ⊤ ≤ funcStabilizer (gs i) := fun i ↦
    isSubgroupPeriodic_iff.mp (isSubgroupPeriodic_of_isPolyMapRel_of_isBounded
      (stabilizers_polynomials_zero hgs_sum i) (hbdd_gs i))
  have _ : (stabilizerPairwiseInf gs ⊤).FiniteIndex := hL_fi
  by_cases hj0 : j = 0
  · subst hj0; have _ : (funcStabilizer f).FiniteIndex := hf_stab
    refine AddSubgroup.finiteIndex_of_le (H := stabilizerPairwiseInf gs ⊤ ⊓ funcStabilizer f)
      fun v ⟨hvL, hvf⟩ ↦ mem_funcStabilizer_iff.mpr fun x ↦ ?_
    have hg0 := mem_funcStabilizer_iff.mp (hgs_per 0 hvL) x
    have hfx := mem_funcStabilizer_iff.mp hvf x
    simp only [gs, ↓reduceIte, Pi.sub_apply] at hg0; linarith
  · exact AddSubgroup.finiteIndex_of_le (by simpa [gs, hj0] using hgs_per j)

/-- On `ℤ^d`, if bounded real functions `fs : Fin r → (Fin d → ℤ) → ℝ` sum to a function `f` with
finite-index stabilizer and `funcStabilizer (fs i) ⊔ funcStabilizer (fs j)` has finite index for
all `i < j`, then every `funcStabilizer (fs j)` has finite index in `ℤ^d`. -/
theorem piecewise_periodic_strt_1 {d r : ℕ} {f : (Fin d → ℤ) → ℝ}
    {fs : Fin r → (Fin d → ℤ) → ℝ} (hf_eq : f = ∑ i, fs i)
    (hbdd : ∀ i : Fin r, Bornology.IsBounded (Set.range (fs i)))
    (hpair : ∀ i j : Fin r, i < j → (funcStabilizer (fs i) ⊔ funcStabilizer (fs j)).FiniteIndex)
    (hf_stab : (funcStabilizer f).FiniteIndex) :
    ∀ j : Fin r, (funcStabilizer (fs j)).FiniteIndex :=
  finiteIndex_stabilizer_of_sum_bounded hf_eq hbdd hpair hf_stab

/-- On `ℤ^2`, the four `1`-periodic subsets `A₀ = {v | v 0 - v 1 = 0}`,
`A₁ = {v | 2 ∣ v 0 + v 1 ∧ v 0 - v 1 ≠ 0}`, `A₂ = {v | v 0 + v 1 = 1}`, and
`A₃ = {v | ¬ 2 ∣ v 0 + v 1 ∧ v 0 + v 1 ≠ 1}` partition `ℤ^2` and `A₀` is not `2`-periodic, yet
no rank-`1` subgroup of `ℤ^2` stabilizes all four subsets simultaneously. -/
theorem not_literal_nice_corollary :
    let A₀ : Set (Fin 2 → ℤ) := {v | v 0 - v 1 = 0}
    let A₁ : Set (Fin 2 → ℤ) := {v | 2 ∣ (v 0 + v 1) ∧ v 0 - v 1 ≠ 0}
    let A₂ : Set (Fin 2 → ℤ) := {v | v 0 + v 1 = 1}
    let A₃ : Set (Fin 2 → ℤ) := {v | ¬ (2 ∣ (v 0 + v 1)) ∧ v 0 + v 1 ≠ 1}
    let A : Fin 4 → Set (Fin 2 → ℤ) := ![A₀, A₁, A₂, A₃]
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (⋃ j : Fin 4, A j) = Set.univ ∧
    (∀ j : Fin 4, IsKPeriodicSet (2 - 1) (A j)) ∧
    (∃ j : Fin 4, ¬ IsKPeriodicSet 2 (A j)) ∧
    ¬ ∃ Γ : AddSubgroup (Fin 2 → ℤ),
        Module.rank ℤ Γ = ((2 - 1 : ℕ) : Cardinal) ∧
        ∀ j : Fin 4, ∀ x ∈ A j, ∀ γ ∈ Γ, x + γ ∈ A j := by
  intro A₀ A₁ A₂ A₃ A
  have mk_per1 : ∀ (u : Fin 2 → ℤ) (_ : u ≠ 0) (S : Set (Fin 2 → ℤ)),
      (∀ (c : Fin 2 → ℤ) (k : ℤ), c + k • u ∈ S ↔ c ∈ S) → IsKPeriodicSet (2 - 1) S :=
    fun u hu S hS ↦ isKPeriodicSet_iff.mpr ⟨AddSubgroup.zmultiples u, by
      let u₀ : AddSubgroup.zmultiples u := ⟨u, AddSubgroup.mem_zmultiples u⟩
      have hli : LinearIndependent ℤ ![u₀] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i; simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hc
        exact (smul_eq_zero.mp (congrArg Subtype.val hc)).resolve_right hu
      simpa [Cardinal.mk_fintype] using hli.cardinal_le_rank,
      add_coe_eq_self_iff.mpr fun c l hl ↦ by
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hl; exact hS c k⟩
  have h11_ne : (![1, 1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have h1m1_ne : (![1, -1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; rw [Set.disjoint_left]; intro v hvi hvj
    fin_cases i <;> fin_cases j <;> simp [A, A₀, A₁, A₂, A₃] at hij hvi hvj <;> omega
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact if h2 : 2 ∣ (v 0 + v 1) then
      if heq : v 0 - v 1 = 0 then ⟨0, heq⟩ else ⟨1, h2, heq⟩
    else if heq : v 0 + v 1 = 1 then ⟨2, heq⟩ else ⟨3, h2, heq⟩
  · intro j; fin_cases j
    · exact mk_per1 ![1, 1] h11_ne _ fun c k ↦ by
        change (c 0 + k * 1) - (c 1 + k * 1) = 0 ↔ c 0 - c 1 = 0; omega
    · exact mk_per1 ![1, 1] h11_ne _ fun c k ↦ by
        change (2 ∣ (c 0 + k * 1) + (c 1 + k * 1) ∧ (c 0 + k * 1) - (c 1 + k * 1) ≠ 0) ↔
          (2 ∣ c 0 + c 1 ∧ c 0 - c 1 ≠ 0)
        rw [show (c 0 + k * 1) + (c 1 + k * 1) = (c 0 + c 1) + 2 * k by ring,
          Int.dvd_add_left ⟨k, rfl⟩]
        exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · exact mk_per1 ![1, -1] h1m1_ne _ fun c k ↦ by
        change (c 0 + k * 1) + (c 1 + k * (-1)) = 1 ↔ c 0 + c 1 = 1; omega
    · exact mk_per1 ![1, -1] h1m1_ne _ fun c k ↦ by
        change (¬ 2 ∣ (c 0 + k * 1) + (c 1 + k * (-1)) ∧ (c 0 + k * 1) + (c 1 + k * (-1)) ≠ 1) ↔
          (¬ 2 ∣ c 0 + c 1 ∧ c 0 + c 1 ≠ 1)
        rw [show (c 0 + k * 1) + (c 1 + k * (-1)) = c 0 + c 1 by ring]
  · refine ⟨0, fun hper ↦ ?_⟩
    obtain ⟨L, hrank, hAL⟩ := isKPeriodicSet_iff.mp hper
    have hL_fi : L.FiniteIndex := (finiteIndex_iff_le_rank L).mpr hrank
    have _ : Finite ((Fin 2 → ℤ) ⧸ L) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hL_fi
    have hpos : 0 < L.index := Nat.pos_of_ne_zero L.index_ne_zero
    have he0_mem : (L.index : ℤ) • (![1, 0] : Fin 2 → ℤ) ∈ L := by
      rw [natCast_zsmul, ← QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' L (L.index • (![1, 0] : Fin 2 → ℤ)) = 0
      rw [map_nsmul]; exact card_nsmul_eq_zero'
    have hadd_mem := (add_coe_eq_self_iff.mp hAL 0 _ he0_mem).mpr
      (by simp [A, A₀] : (0 : Fin 2 → ℤ) ∈ A 0)
    change (0 + (L.index : ℤ) * 1) - (0 + (L.index : ℤ) * 0) = 0 at hadd_mem; omega
  · rintro ⟨Γ, hrank, hstab⟩
    have hne_bot : Γ ≠ ⊥ := fun hbot ↦ by
      subst hbot
      rw [show Module.rank ℤ (⊥ : AddSubgroup (Fin 2 → ℤ)) = 0 from rank_bot _ _] at hrank
      norm_num at hrank
    obtain ⟨γ, hγΓ, hγ0⟩ : ∃ γ ∈ Γ, γ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne_bot (le_antisymm (fun x hx ↦ AddSubgroup.mem_bot.mpr (hall x hx)) bot_le)
    have hγA0 := hstab 0 0 (by simp [A, A₀]) γ hγΓ
    have hγA2 := hstab 2 ![1, 0] (by simp [A, A₂]) γ hγΓ
    change (0 + γ 0) - (0 + γ 1) = 0 at hγA0
    change (1 + γ 0) + (0 + γ 1) = 1 at hγA2
    apply hγ0; ext i; fin_cases i <;> [change γ 0 = 0; change γ 1 = 0] <;> omega

private theorem indicator_sum_partition {G : Type*} {r : ℕ} {A : Fin r → Set G}
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hcov : (⋃ j : Fin r, A j) = Set.univ) :
    (1 : G → ℝ) = ∑ j : Fin r, Set.indicator (A j) (1 : G → ℝ) := by
  ext x; rw [Pi.one_apply, Finset.sum_apply]
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
  rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ by
      simp [Set.disjoint_left.mp (hdisj hjne.symm) hj₀])
    (fun h ↦ (h (Finset.mem_univ j₀)).elim)]; simp [hj₀]

private theorem isKPeriodicSet_of_finiteIndex_indicator_real {d : ℕ} {S : Set (Fin d → ℤ)}
    (hfi : (funcStabilizer (Set.indicator S (1 : (Fin d → ℤ) → ℝ))).FiniteIndex) :
    IsKPeriodicSet d S := by
  refine isKPeriodicSet_iff.mpr ⟨funcStabilizer (Set.indicator S (1 : (Fin d → ℤ) → ℝ)),
    (finiteIndex_iff_le_rank _).mp hfi, add_coe_eq_self_iff.mpr fun x l hl ↦ ?_⟩
  have hst := mem_funcStabilizer_iff.mp hl x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx, Pi.one_apply] at hst
    exact ⟨fun _ ↦ hx, fun _ ↦ by_contra fun hnot ↦ by
      rw [Set.indicator_of_notMem hnot] at hst; norm_num at hst⟩
  · simp only [Set.indicator_of_notMem hx] at hst
    exact ⟨fun hmem ↦ by rw [Set.indicator_of_mem hmem, Pi.one_apply] at hst; norm_num at hst,
      fun hmem ↦ (hx hmem).elim⟩

private theorem exists_subgroup_le_rank_eq {d k : ℕ} {L : AddSubgroup (Fin d → ℤ)}
    (hk : (k : Cardinal) ≤ Module.rank ℤ L) :
    ∃ Γ : AddSubgroup (Fin d → ℤ), Γ ≤ L ∧ Module.rank ℤ Γ = (k : Cardinal) := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) L.toIntSubmodule
  have hn : k ≤ n := Nat.cast_le.mp <| hk.trans_eq (by
    change Module.rank ℤ L.toIntSubmodule = (n : Cardinal)
    simpa [Cardinal.mk_fintype] using b.mk_eq_rank.symm)
  let v : Fin k → Fin d → ℤ := fun i ↦ (b ⟨i.1, by omega⟩).1
  have hv_li : LinearIndependent ℤ v := by
    have hli := b.linearIndependent.comp (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin n))
      fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
    rw [linearIndependent_iff'] at hli ⊢
    exact fun s c hc i hi ↦ hli s c (Subtype.ext (by simpa [v] using hc)) i hi
  refine ⟨AddSubgroup.closure (Set.range fun t : Fin k ↦ (1 : ℤ) • v t),
    (AddSubgroup.closure_le L).mpr fun _ ⟨t, ht⟩ ↦ ?_,
    rank_closure_smul_eq_of_linearIndependent (q := 1) one_ne_zero hv_li⟩
  dsimp only at ht; rw [← ht, one_zsmul]; exact (b _).2

private theorem merge_partition_finsets {d r : ℕ} (f : Fin r → (Fin d → ℤ) → ℝ)
    (n : ℕ) (ℬ : Finset (Finset (Fin r))) (hcard : ℬ.card = n)
    (hne : ∀ B ∈ ℬ, B.Nonempty) (hdisjB : (ℬ : Set (Finset (Fin r))).PairwiseDisjoint id)
    (hbi : ℬ.biUnion id = Finset.univ)
    (hinf : ∀ B ∈ ℬ, ((d - 1 : ℕ) : Cardinal) ≤
      Module.rank ℤ (⨅ j ∈ B, funcStabilizer (f j) : AddSubgroup (Fin d → ℤ))) :
    ∃ ℬ' : Finset (Finset (Fin r)), (∀ B ∈ ℬ', B.Nonempty) ∧
      (ℬ' : Set (Finset (Fin r))).PairwiseDisjoint id ∧ ℬ'.biUnion id = Finset.univ ∧
      (∀ B ∈ ℬ', ((d - 1 : ℕ) : Cardinal) ≤
        Module.rank ℤ (⨅ j ∈ B, funcStabilizer (f j) : AddSubgroup (Fin d → ℤ))) ∧
      (∀ B₁ ∈ ℬ', ∀ B₂ ∈ ℬ', B₁ ≠ B₂ →
        (funcStabilizer (∑ j ∈ B₁, f j) ⊔ funcStabilizer (∑ j ∈ B₂, f j)).FiniteIndex) := by
  classical
  induction n using Nat.strong_induction_on generalizing ℬ with
  | ind n ih =>
    by_cases hfin : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ →
        (funcStabilizer (∑ j ∈ B₁, f j) ⊔ funcStabilizer (∑ j ∈ B₂, f j)).FiniteIndex
    · exact ⟨ℬ, hne, hdisjB, hbi, hinf, hfin⟩
    · push Not at hfin; obtain ⟨B₁, hB₁, B₂, hB₂, hBne, hnot⟩ := hfin
      let L : Finset (Fin r) → AddSubgroup (Fin d → ℤ) := fun B ↦ ⨅ j ∈ B, funcStabilizer (f j)
      have hL_le : ∀ B : Finset (Fin r), L B ≤ funcStabilizer (∑ j ∈ B, f j) := fun B v hv ↦
        mem_funcStabilizer_iff.mpr fun x ↦ by
          simp only [Finset.sum_apply]
          exact Finset.sum_congr rfl fun j hj ↦ mem_funcStabilizer_iff.mp
            (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hv j) hj) x
      have hL_inf : ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ (L B₁ ⊓ L B₂ : AddSubgroup _) :=
        (rank_inf_ge_pred_or_sup_finiteIndex (hinf B₁ hB₁) (hinf B₂ hB₂)).resolve_right
          fun _ ↦ hnot (AddSubgroup.finiteIndex_of_le (sup_le_sup (hL_le B₁) (hL_le B₂)))
      let ℬ₀ := (ℬ.erase B₁).erase B₂; let ℬ₁ := insert (B₁ ∪ B₂) ℬ₀
      have hcard_lt : ℬ₁.card < n := by
        have h1 : (ℬ.erase B₁).card = n - 1 := hcard ▸ Finset.card_erase_of_mem hB₁
        have h2 : ℬ₀.card = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hBne.symm, hB₂⟩), h1]; omega
        have hge2 : 2 ≤ n := hcard ▸ Finset.one_lt_card.mpr ⟨B₁, hB₁, B₂, hB₂, hBne⟩
        exact (Finset.card_insert_le _ _).trans_lt (by omega)
      have hdisj12 : ∀ C ∈ ℬ₀, Disjoint (B₁ ∪ B₂) C := fun C hC ↦ by
        have ⟨hC2, hC1, hCℬ⟩ : C ≠ B₂ ∧ C ≠ B₁ ∧ C ∈ ℬ := by simpa [ℬ₀] using hC
        exact Finset.disjoint_union_left.mpr
          ⟨hdisjB hB₁ hCℬ (Ne.symm hC1), hdisjB hB₂ hCℬ (Ne.symm hC2)⟩
      refine ih ℬ₁.card hcard_lt ℬ₁ rfl ?_ ?_ ?_ ?_
      · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB0
        · exact (hne B₁ hB₁).mono Finset.subset_union_left
        · exact hne B (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB0))
      · intro C₁ hC₁ C₂ hC₂ hneC
        rcases Finset.mem_insert.mp hC₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hC₂ with rfl | h2
        · exact (hneC rfl).elim
        · exact hdisj12 C₂ h2
        · exact (hdisj12 C₁ h1).symm
        · exact hdisjB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hneC
      · ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp (hbi.symm ▸ Finset.mem_univ x)
        by_cases h1 : B = B₁
        · exact ⟨B₁ ∪ B₂, Finset.mem_insert_self _ _, Finset.mem_union_left _ (h1 ▸ hxB)⟩
        · by_cases h2 : B = B₂
          · exact ⟨B₁ ∪ B₂, Finset.mem_insert_self _ _, Finset.mem_union_right _ (h2 ▸ hxB)⟩
          · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨h2, Finset.mem_erase.mpr ⟨h1, hB⟩⟩), hxB⟩
      · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB0
        · have hle : L B₁ ⊓ L B₂ ≤ L (B₁ ∪ B₂) := fun v ⟨hv1, hv2⟩ ↦
            AddSubgroup.mem_iInf.mpr fun j ↦ AddSubgroup.mem_iInf.mpr fun hj ↦
              (Finset.mem_union.mp hj).elim
                (fun h1 ↦ AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hv1 j) h1)
                (fun h2 ↦ AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hv2 j) h2)
          exact hL_inf.trans (Submodule.rank_mono
            (show (L B₁ ⊓ L B₂).toIntSubmodule ≤ (L (B₁ ∪ B₂)).toIntSubmodule from hle))
        · exact hinf B (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB0))

/-- For any partition `ℤ^d = ⊎_{j : Fin r} A j` into `(d - 1)`-periodic subsets, either all `A j`
share a common rank-`(d - 1)` period subgroup `Γ ≤ ℤ^d`, or the partition coarsens into `m' ≥ 2`
pairwise disjoint `d`-periodic blocks `⋃_{j ∈ P k} A j` such that within each block `P k` the
constituent sets share a rank-`(d - 1)` period subgroup. -/
theorem nice_corollary_exists_nonperiodic_merged_piece {d r : ℕ}
    {A : Fin r → Set (Fin d → ℤ)} (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcov : (⋃ j : Fin r, A j) = Set.univ) (hper : ∀ j : Fin r, IsKPeriodicSet (d - 1) (A j)) :
    (∃ Γ : AddSubgroup (Fin d → ℤ), Module.rank ℤ Γ = ((d - 1 : ℕ) : Cardinal) ∧
      ∀ j : Fin r, ∀ x ∈ A j, ∀ γ ∈ Γ, x + γ ∈ A j) ∨
    (∃ (m' : ℕ) (P : Fin m' → Finset (Fin r)),
      2 ≤ m' ∧ (∀ k : Fin m', (P k).Nonempty) ∧
      Pairwise (fun k₁ k₂ : Fin m' ↦ Disjoint (P k₁) (P k₂)) ∧
      Finset.univ.biUnion P = Finset.univ ∧
      (∀ k : Fin m', IsKPeriodicSet d (⋃ j ∈ P k, A j)) ∧
      (∀ k : Fin m', ((d - 1 : ℕ) : Cardinal) ≤
        Module.rank ℤ (⨅ j ∈ P k,
          funcStabilizer (Set.indicator (A j) (1 : (Fin d → ℤ) → ℝ)) :
          AddSubgroup (Fin d → ℤ)))) := by
  classical
  have hr_pos : 0 < r := by
    by_contra hr0; rcases Nat.eq_zero_of_not_pos hr0 with rfl
    exact Fin.elim0 (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (0 : Fin d → ℤ))).choose
  let f : Fin r → (Fin d → ℤ) → ℝ := fun j ↦ Set.indicator (A j) (1 : (Fin d → ℤ) → ℝ)
  have hf_sum : (1 : (Fin d → ℤ) → ℝ) = ∑ j : Fin r, f j := indicator_sum_partition hdisj hcov
  have hf_per : ∀ j : Fin r, IsKPeriodicFunc (d - 1) (f j) := fun j ↦ by
    obtain ⟨L, hrank, hAL⟩ := isKPeriodicSet_iff.mp (hper j)
    refine isKPeriodicFunc_iff_exists_subgroup.mpr ⟨L, hrank,
      isSubgroupPeriodic_iff_forall.mpr fun x l hl ↦ ?_⟩
    have hiff := add_coe_eq_self_iff.mp hAL x l hl
    by_cases hx : x ∈ A j
    · simp [f, hx, hiff.mpr hx]
    · simp [f, hx, show x + l ∉ A j from fun h ↦ hx (hiff.mp h)]
  let ℬinit : Finset (Finset (Fin r)) := Finset.univ.image fun j : Fin r ↦ ({j} : Finset (Fin r))
  obtain ⟨ℬ, hℬ_ne, hℬ_disj, hℬ_bi, hℬ_inf, hℬ_pw⟩ :=
    merge_partition_finsets f ℬinit.card ℬinit rfl
      (fun B hB ↦ let ⟨j, _, h⟩ := Finset.mem_image.mp hB; h ▸ Finset.singleton_nonempty j)
      (fun B₁ h1 B₂ h2 hne ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h))
      (by ext x; simp [ℬinit])
      (fun B hB ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
        rw [show (⨅ i ∈ ({j} : Finset (Fin r)), funcStabilizer (f i)) = funcStabilizer (f j) by
          ext v; simp]
        exact isKPeriodicFunc_iff.mp (hf_per j))
  let m' := ℬ.card; let eB : Fin m' ≃ {B // B ∈ ℬ} := ℬ.equivFin.symm
  let P : Fin m' → Finset (Fin r) := fun k ↦ (eB k).1
  have hP_disj : Pairwise (fun k₁ k₂ : Fin m' ↦ Disjoint (P k₁) (P k₂)) := fun k₁ k₂ hne ↦
    hℬ_disj (eB k₁).2 (eB k₂).2 fun h ↦ hne (eB.injective (Subtype.ext h))
  have hP_bi : Finset.univ.biUnion P = Finset.univ := by
    rw [← hℬ_bi]; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨P k, (eB k).2, hk⟩, fun ⟨B, hB, hx⟩ ↦ ⟨eB.symm ⟨B, hB⟩, by simpa [P]⟩⟩
  have hm'_pos : 1 ≤ m' := Finset.card_pos.mpr <|
    let ⟨B, hB, _⟩ := Finset.mem_biUnion.mp (hℬ_bi.symm ▸ Finset.mem_univ (⟨0, hr_pos⟩ : Fin r))
    ⟨B, hB⟩
  by_cases hm1 : m' = 1
  · let k₀ : Fin m' := ⟨0, by omega⟩
    have hP0_univ : P k₀ = Finset.univ := by
      ext j; simp only [Finset.mem_univ, iff_true]
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (hP_bi.symm ▸ Finset.mem_univ j)
      rwa [show k = k₀ from Fin.ext (by have := k.2; omega)] at hk
    obtain ⟨Γ, hΓ_le, hΓ_rank⟩ := exists_subgroup_le_rank_eq (hℬ_inf (P k₀) (eB k₀).2)
    refine Or.inl ⟨Γ, hΓ_rank, fun j x hx γ hγ ↦ ?_⟩
    have hst := mem_funcStabilizer_iff.mp (AddSubgroup.mem_iInf.mp
      (AddSubgroup.mem_iInf.mp (hΓ_le hγ) j) (hP0_univ.symm ▸ Finset.mem_univ j)) x
    simp only [f, Set.indicator_of_mem hx, Pi.one_apply] at hst
    by_contra hnot; rw [Set.indicator_of_notMem hnot] at hst; norm_num at hst
  let hs : Fin m' → (Fin d → ℤ) → ℝ := fun k ↦ ∑ j ∈ P k, f j
  have hs_ind : ∀ k : Fin m', hs k = Set.indicator (⋃ j ∈ P k, A j) (1 : (Fin d → ℤ) → ℝ) :=
    fun k ↦ by
      ext x; simp only [hs, Finset.sum_apply]
      by_cases hx : x ∈ ⋃ j ∈ P k, A j
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        obtain ⟨j₀, hj₀P, hj₀A⟩ := Set.mem_iUnion₂.mp hx
        rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ by
            simp [f, Set.disjoint_left.mp (hdisj hjne.symm) hj₀A])
          (fun h ↦ (h hj₀P).elim)]; simp [f, hj₀A]
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_eq_zero fun j hj ↦ by
          simp [f, show x ∉ A j from fun h ↦ hx (Set.mem_iUnion₂.mpr ⟨j, hj, h⟩)]
  have hs_bdd : ∀ k : Fin m', Bornology.IsBounded (Set.range (hs k)) := fun k ↦ by
    rw [hs_ind k]
    exact (Metric.isBounded_Icc (0 : ℝ) 1).subset fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; by_cases h : x ∈ ⋃ j ∈ P k, A j <;> simp [h]
  have hs_sum : (1 : (Fin d → ℤ) → ℝ) = ∑ k : Fin m', hs k := by
    ext x; rw [hf_sum, Finset.sum_apply, Finset.sum_apply, ← hP_bi,
      Finset.sum_biUnion (fun a _ b _ hab ↦ hP_disj hab)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [hs, Finset.sum_apply]
  have hs_fi := piecewise_periodic_strt_1 hs_sum hs_bdd (fun i j hij ↦
    hℬ_pw (P i) (eB i).2 (P j) (eB j).2 fun h ↦ hij.ne (eB.injective (Subtype.ext h)))
    finiteIndex_funcStabilizer_one
  exact Or.inr ⟨m', P, by omega, fun k ↦ hℬ_ne (P k) (eB k).2, hP_disj, hP_bi,
    fun k ↦ isKPeriodicSet_of_finiteIndex_indicator_real (hs_ind k ▸ hs_fi k),
    fun k ↦ hℬ_inf (P k) (eB k).2⟩

/-- If `ℤ^d = ⊎_{j : Fin r} A j` is a partition into subsets whose indicator stabilizers satisfy
`(stab(1_{A i}) ⊔ stab(1_{A j})).FiniteIndex` for all `i < j`, then every `A j` is
`d`-periodic. -/
theorem nice_corollary_of_pairwise_sup_finiteIndex {d r : ℕ}
    {A : Fin r → Set (Fin d → ℤ)} (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcov : (⋃ j : Fin r, A j) = Set.univ)
    (hpair : ∀ i j : Fin r, i < j →
      (funcStabilizer (Set.indicator (A i) (1 : (Fin d → ℤ) → ℝ)) ⊔
        funcStabilizer (Set.indicator (A j) (1 : (Fin d → ℤ) → ℝ))).FiniteIndex) :
    ∀ j : Fin r, IsKPeriodicSet d (A j) :=
  let hf_bdd : ∀ j : Fin r, Bornology.IsBounded
      (Set.range (Set.indicator (A j) (1 : (Fin d → ℤ) → ℝ))) := fun j ↦
    (Metric.isBounded_Icc (0 : ℝ) 1).subset fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; by_cases h : x ∈ A j <;> simp [h]
  fun j ↦ isKPeriodicSet_of_finiteIndex_indicator_real (piecewise_periodic_strt_1
    (indicator_sum_partition hdisj hcov) hf_bdd hpair finiteIndex_funcStabilizer_one j)

end Lemma61AndNiceCorollary

end Papers.arxiv_2301_11255
