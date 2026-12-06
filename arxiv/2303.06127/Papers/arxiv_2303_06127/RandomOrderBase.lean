module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Borodin, Christodoulos Karavasilis,
   "Any-Order Online Interval Selection", arXiv:2303.06127, https://arxiv.org/abs/2303.06127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06127.Defs
public import Papers.arxiv_2303_06127.RandDefs
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Random-Order Base & Lemmas 5.1–5.2

Foundation for Section 5 of Allan Borodin and Christodoulos Karavasilis,
*Any-Order Online Interval Selection* (`arXiv:2303.06127`, `main.tex:624-693`):

- Random-order arrival distribution (`randomOrderPMF`, `randomOrderExpectedSize`) and
  combinatorial fiber-uniform permutation bounds on `romBadInst I₁ I₂ I₃ M`
  (Figures `fig:rom_inst` and `fig:rom-bad-2`).
- Lemma 5.1 (`lemma_always_replace_cr_2`, `main.tex:681-686`): always-replace algorithms have
  random-order competitive ratio at least `2`.
- Lemma 5.2 (`lemma_never_replace_cr_2`, `main.tex:688-693`): never-replace algorithms have
  random-order competitive ratio at least `2`.
-/

public section

namespace Papers.arxiv_2303_06127

open scoped ENNReal

/-! ### Random-Order Model & Combinatorial Permutation Bounds -/

/-- Output distribution of deterministic memoryless algorithm `A` when `inst` arrives in uniformly
random order (`main.tex:625`). -/
public noncomputable def randomOrderPMF (A : DetMemAlg) (inst : List HalfOpenInterval) :
    PMF (Finset HalfOpenInterval) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin inst.length))).map
    (fun σ ↦ A.run (permuteList inst σ))

/-- Expected solution cardinality of `A` on `inst` under uniformly random arrival order. -/
public noncomputable def randomOrderExpectedSize (A : DetMemAlg)
    (inst : List HalfOpenInterval) : ℝ :=
  expectedCard (randomOrderPMF A inst)

/-- Exact finite-average formula for `randomOrderExpectedSize`. -/
public theorem randomOrderExpectedSize_eq_avg (A : DetMemAlg) (inst : List HalfOpenInterval) :
    randomOrderExpectedSize A inst =
      (∑ σ : Equiv.Perm (Fin inst.length), ((A.run (permuteList inst σ)).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin inst.length)) : ℝ) := by
  classical
  rw [randomOrderExpectedSize, expectedCard_eq]
  let N := Fintype.card (Equiv.Perm (Fin inst.length))
  have hNpos : 0 < N := Fintype.card_pos
  have hLHS : (∑' S : Finset HalfOpenInterval,
      ((randomOrderPMF A inst) S).toReal * (S.card : ℝ)) =
      (∑' S : Finset HalfOpenInterval,
        ((randomOrderPMF A inst) S) * (S.card : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun S ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ S) (ENNReal.natCast_ne_top _))]
    congr 1; funext S
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [hLHS, randomOrderPMF, Cslib.Probability.PMF.tsum_map_mul, tsum_fintype]
  have huf : ∀ σ : Equiv.Perm (Fin inst.length),
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin inst.length)) σ = (N : ℝ≥0∞)⁻¹ := by
    intro σ
    rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [huf]
  rw [ENNReal.toReal_sum (fun σ _ ↦
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hNpos.ne'))
      (ENNReal.natCast_ne_top _))]
  have hterm : ∀ σ : Equiv.Perm (Fin inst.length),
      ((N : ℝ≥0∞)⁻¹ * ((A.run (permuteList inst σ)).card : ℝ≥0∞)).toReal =
      ((A.run (permuteList inst σ)).card : ℝ) / (N : ℝ) := by
    intro σ
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      inv_mul_eq_div]
  rw [Finset.sum_congr rfl (fun σ _ ↦ hterm σ), Finset.sum_div]

/-- Lower bound on the random-order probability of event `P` from a set `G` of permutations. -/
public theorem randomOrderProb_ge_of_subset (A : DetMemAlg) (inst : List HalfOpenInterval)
    {P : Finset HalfOpenInterval → Prop} {G : Finset (Equiv.Perm (Fin inst.length))}
    (hG : ∀ σ ∈ G, P (A.run (permuteList inst σ))) :
    ENNReal.ofReal ((G.card : ℝ) / (Fintype.card (Equiv.Perm (Fin inst.length)) : ℝ)) ≤
      (randomOrderPMF A inst).toOuterMeasure {S | P S} := by
  classical
  let N := Fintype.card (Equiv.Perm (Fin inst.length))
  have hNpos : 0 < N := Fintype.card_pos
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  rw [randomOrderPMF, PMF.toOuterMeasure_apply]
  have hmap : (∑' S : Finset HalfOpenInterval,
      ({S | P S} : Set (Finset HalfOpenInterval)).indicator
        ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin inst.length))).map
          (fun σ ↦ A.run (permuteList inst σ))) S) =
      ∑' σ : Equiv.Perm (Fin inst.length),
        Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin inst.length)) σ *
          ({S | P S} : Set (Finset HalfOpenInterval)).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (A.run (permuteList inst σ)) := by
    have h1 := Cslib.Probability.PMF.tsum_map_mul
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin inst.length)))
      (fun σ ↦ A.run (permuteList inst σ))
      (fun S ↦ ({S | P S} : Set (Finset HalfOpenInterval)).indicator (fun _ ↦ (1 : ℝ≥0∞)) S)
    rw [← h1]
    apply tsum_congr
    intro S
    by_cases hPS : P S <;> simp [Set.indicator, hPS]
  rw [hmap, tsum_fintype]
  have huf : ∀ σ : Equiv.Perm (Fin inst.length),
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin inst.length)) σ = (N : ℝ≥0∞)⁻¹ := by
    intro σ; rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [huf]
  have hle : ∑ σ ∈ G, (N : ℝ≥0∞)⁻¹ ≤
      ∑ σ : Equiv.Perm (Fin inst.length), (N : ℝ≥0∞)⁻¹ *
        ({S | P S} : Set (Finset HalfOpenInterval)).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (A.run (permuteList inst σ)) := by
    calc
      ∑ σ ∈ G, (N : ℝ≥0∞)⁻¹
          = ∑ σ ∈ G, (N : ℝ≥0∞)⁻¹ *
              ({S | P S} : Set (Finset HalfOpenInterval)).indicator (fun _ ↦ (1 : ℝ≥0∞))
                (A.run (permuteList inst σ)) := by
            apply Finset.sum_congr rfl
            intro σ hσ
            simp [Set.indicator, hG σ hσ]
      _ ≤ ∑ σ ∈ Finset.univ, (N : ℝ≥0∞)⁻¹ *
              ({S | P S} : Set (Finset HalfOpenInterval)).indicator (fun _ ↦ (1 : ℝ≥0∞))
                (A.run (permuteList inst σ)) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ G)
  refine le_trans ?_ hle
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_div_of_pos hNposR, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- Upper bound on `randomOrderExpectedSize` from a good set of permutations `G` on which `A`
outputs at most `1` interval. -/
public theorem randomOrderExpectedSize_le_of_good_event (A : DetMemAlg)
    (inst : List HalfOpenInterval) {G : Finset (Equiv.Perm (Fin inst.length))}
    (hG : ∀ σ ∈ G, (A.run (permuteList inst σ)).card ≤ 1) :
    randomOrderExpectedSize A inst ≤
      1 + (1 - (G.card : ℝ) / (Fintype.card (Equiv.Perm (Fin inst.length)) : ℝ)) *
        (optSize inst : ℝ) := by
  classical
  let N := Fintype.card (Equiv.Perm (Fin inst.length))
  have hNpos : 0 < N := Fintype.card_pos
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  rw [randomOrderExpectedSize_eq_avg]
  have hsplit : ∑ σ : Equiv.Perm (Fin inst.length), ((A.run (permuteList inst σ)).card : ℝ) =
      (∑ σ ∈ G, ((A.run (permuteList inst σ)).card : ℝ)) +
      (∑ σ ∈ Finset.univ \ G, ((A.run (permuteList inst σ)).card : ℝ)) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ G)]
  have h1 : ∑ σ ∈ G, ((A.run (permuteList inst σ)).card : ℝ) ≤ (G.card : ℝ) := by
    calc
      ∑ σ ∈ G, ((A.run (permuteList inst σ)).card : ℝ) ≤ ∑ _σ ∈ G, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro σ hσ; exact_mod_cast hG σ hσ
      _ = (G.card : ℝ) := by simp
  have h2 : ∑ σ ∈ Finset.univ \ G, ((A.run (permuteList inst σ)).card : ℝ) ≤
      ((N - G.card : ℕ) : ℝ) * (optSize inst : ℝ) := by
    have hcard_diff : (Finset.univ \ G).card = N - G.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    calc
      ∑ σ ∈ Finset.univ \ G, ((A.run (permuteList inst σ)).card : ℝ)
          ≤ ∑ _σ ∈ Finset.univ \ G, (optSize inst : ℝ) := by
            apply Finset.sum_le_sum; intro σ _
            have hle := card_le_optSize_of_isFeasibleFor (A.run_isFeasibleFor (permuteList inst σ))
            rw [optSize_permuteList] at hle
            exact_mod_cast hle
      _ = ((Finset.univ \ G).card : ℝ) * (optSize inst : ℝ) := by simp
      _ = ((N - G.card : ℕ) : ℝ) * (optSize inst : ℝ) := by rw [hcard_diff]
  have hG_le : G.card ≤ N := by
    have := Finset.card_le_univ G
    exact this
  have hcast_sub : ((N - G.card : ℕ) : ℝ) = (N : ℝ) - (G.card : ℝ) := Nat.cast_sub hG_le
  have hG_le_N : (G.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hG_le
  rw [div_le_iff₀ hNposR]
  have hRHS : (1 + (1 - (G.card : ℝ) / (N : ℝ)) * (optSize inst : ℝ)) * (N : ℝ) =
      (N : ℝ) + ((N : ℝ) - (G.card : ℝ)) * (optSize inst : ℝ) := by
    field_simp [ne_of_gt hNposR]
  rw [hsplit, hRHS]
  rw [hcast_sub] at h2
  linarith

/-! ### Main Random-Order Bad Instance `romBadInst` (Figures `fig:rom_inst` & `fig:rom-bad-2`) -/

/-- The random-order bad instance (`main.tex:633-679, 715-760`): one copy of `I₂`, one copy of
`I₃`, and `M` identical copies of `I₁`. -/
public def romBadInst (I₁ I₂ I₃ : HalfOpenInterval) (M : ℕ) : List HalfOpenInterval :=
  I₂ :: I₃ :: List.replicate M I₁

/-- Length of `romBadInst I₁ I₂ I₃ M` is `M + 2`. -/
@[simp]
public theorem length_romBadInst (I₁ I₂ I₃ : HalfOpenInterval) (M : ℕ) :
    (romBadInst I₁ I₂ I₃ M).length = M + 2 := by
  simp [romBadInst]

/-- Single-length property of `romBadInst`. -/
public theorem numDistinctLengths_romBadInst {I₁ I₂ I₃ : HalfOpenInterval} {L : ℝ}
    (h1 : I₁.length = L) (h2 : I₂.length = L) (h3 : I₃.length = L) (M : ℕ) :
    numDistinctLengths (romBadInst I₁ I₂ I₃ M) = 1 := by
  classical
  have hset : distinctLengths (romBadInst I₁ I₂ I₃ M) = {L} := by
    ext x
    rw [mem_distinctLengths_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨I, hI, rfl⟩
      simp only [romBadInst, List.mem_cons, List.mem_replicate] at hI
      rcases hI with rfl | rfl | ⟨_, rfl⟩
      · exact h2
      · exact h3
      · exact h1
    · rintro rfl
      exact ⟨I₂, by simp [romBadInst], h2⟩
  rw [numDistinctLengths_eq, hset, Finset.card_singleton]

/-- Optimal offline size of `romBadInst` is `2` whenever `I₂` and `I₃` are disjoint and `I₁`
conflicts with both. -/
public theorem optSize_romBadInst {I₁ I₂ I₃ : HalfOpenInterval}
    (h12 : I₁.Conflicts I₂) (h13 : I₁.Conflicts I₃) (h23 : ¬ I₂.Conflicts I₃) (M : ℕ) :
    optSize (romBadInst I₁ I₂ I₃ M) = 2 := by
  classical
  have hne23 : I₂ ≠ I₃ := fun h ↦ h23 (h ▸ HalfOpenInterval.conflicts_self I₂)
  have hne12 : I₁ ≠ I₂ := fun h ↦ h23 (h ▸ h13)
  have hne13 : I₁ ≠ I₃ := fun h ↦ h23 (h ▸ h12.symm)
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor (romBadInst I₁ I₂ I₃ M)
    rw [← hcard]
    by_cases h1 : I₁ ∈ S
    · have hsub : S ⊆ {I₁} := by
        intro X hX
        rw [Finset.mem_singleton]
        have hm := hS.mem hX
        simp only [romBadInst, List.mem_cons, List.mem_replicate] at hm
        rcases hm with rfl | rfl | ⟨_, rfl⟩
        · exact absurd h12.symm (hS.feasible.not_conflicts hX h1 (Ne.symm hne12))
        · exact absurd h13.symm (hS.feasible.not_conflicts hX h1 (Ne.symm hne13))
        · rfl
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : S ⊆ {I₂, I₃} := by
        intro X hX
        have hm := hS.mem hX
        simp only [romBadInst, List.mem_cons, List.mem_replicate] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm with rfl | rfl | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hX h1
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hne23])
  · have hfe : IsFeasibleFor (romBadInst I₁ I₂ I₃ M) {I₂, I₃} := by
      refine IsFeasibleFor.mk ?_ ?_
      · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        simp only [romBadInst, List.mem_cons]
        rcases hX with rfl | rfl <;> tauto
      · rw [isFeasible_iff]
        intro X hX Y hY hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hne
        · exact h23
        · exact fun hc ↦ h23 hc.symm
        · exact absurd rfl hne
    have hcard := card_le_optSize_of_isFeasibleFor hfe
    rwa [Finset.card_pair hne23] at hcard

/-- Fiber-uniformity lemma for ordered pairs `(σ.symm 0, σ.symm 1)` of permutations of `Fin N`:
for any subset `G` of distinct pairs, the fraction of permutations landing in `G` equals
`G.card / (N * (N - 1))`. -/
private theorem perm_pair_fraction {N : ℕ} (hN : 2 ≤ N)
    (G : Finset (Fin N × Fin N)) (hG : ∀ p ∈ G, p.1 ≠ p.2) :
    let z0 : Fin N := ⟨0, by omega⟩
    let z1 : Fin N := ⟨1, by omega⟩
    let pairOf : Equiv.Perm (Fin N) → Fin N × Fin N := fun σ ↦ (σ.symm z0, σ.symm z1)
    (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ ↦ pairOf σ ∈ G)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
      (G.card : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
  classical
  dsimp only
  let z0 : Fin N := ⟨0, by omega⟩
  let z1 : Fin N := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  let pairOf : Equiv.Perm (Fin N) → Fin N × Fin N := fun σ ↦ (σ.symm z0, σ.symm z1)
  let D : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  let fib : Fin N × Fin N → Finset (Equiv.Perm (Fin N)) :=
    fun p ↦ Finset.univ.filter (fun σ ↦ pairOf σ = p)
  have hfib_eq : ∀ p ∈ D, (fib p).card = (fib (z0, z1)).card := by
    intro p hp
    have hab : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let τ₁ : Equiv.Perm (Fin N) := Equiv.swap z0 p.1
    have hτ₁0 : τ₁ z0 = p.1 := Equiv.swap_apply_left z0 p.1
    have hτ₁1_ne : τ₁ z1 ≠ p.1 := by
      rw [← hτ₁0]
      exact fun heq ↦ hz01 (τ₁.injective heq).symm
    let τ₂ : Equiv.Perm (Fin N) := Equiv.swap (τ₁ z1) p.2
    let τ : Equiv.Perm (Fin N) := τ₁.trans τ₂
    have hτ0 : τ z0 = p.1 := by
      simp only [τ, Equiv.trans_apply, hτ₁0, τ₂]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ₁1_ne) hab
    have hτ1 : τ z1 = p.2 := by
      simp only [τ, Equiv.trans_apply, τ₂]
      exact Equiv.swap_apply_left _ _
    refine (Finset.card_bij (fun σ _ ↦ τ.symm.trans σ) ?_ ?_ ?_).symm
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : σ.symm z0 = z0 := congrArg Prod.fst hσ.2
      have h1 : σ.symm z1 = z1 := congrArg Prod.snd hσ.2
      ext
      · simp [pairOf, h0, hτ0]
      · simp [pairOf, h1, hτ1]
    · intro σ₁ _ σ₂ _ heq
      apply Equiv.ext
      intro x
      have h := congrArg (fun ρ ↦ ρ (τ x)) heq
      simpa using h
    · intro ρ hρ
      refine ⟨τ.trans ρ, ?_, by ext x; simp⟩
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : ρ.symm z0 = p.1 := congrArg Prod.fst hρ.2
      have h1 : ρ.symm z1 = p.2 := congrArg Prod.snd hρ.2
      have hτinv0 : τ.symm p.1 = z0 := by rw [← hτ0, Equiv.symm_apply_apply]
      have hτinv1 : τ.symm p.2 = z1 := by rw [← hτ1, Equiv.symm_apply_apply]
      ext
      · simp [pairOf, h0, hτinv0]
      · simp [pairOf, h1, hτinv1]
  have hF_pos : 0 < (fib (z0, z1)).card := by
    refine Finset.card_pos.mpr ⟨Equiv.refl (Fin N), ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [pairOf]⟩
  have hsum_set : ∀ (S : Finset (Fin N × Fin N)), S ⊆ D →
      (Finset.univ.filter (fun σ ↦ pairOf σ ∈ S)).card = S.card * (fib (z0, z1)).card := by
    intro S hSD
    have hcard := Finset.card_eq_sum_card_fiberwise (f := pairOf)
      (s := Finset.univ.filter (fun σ ↦ pairOf σ ∈ S)) (t := S)
      (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)
    rw [hcard]
    have hfeq : ∀ p ∈ S,
        ((Finset.univ.filter (fun σ ↦ pairOf σ ∈ S)).filter (fun σ ↦ pairOf σ = p)).card =
        (fib (z0, z1)).card := by
      intro p hp
      have heq_f : (Finset.univ.filter (fun σ ↦ pairOf σ ∈ S)).filter (fun σ ↦ pairOf σ = p) =
          fib p := by
        ext σ; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hp, h⟩⟩
      rw [heq_f, hfib_eq p (hSD hp)]
    rw [Finset.sum_congr rfl hfeq, Finset.sum_const, smul_eq_mul]
  have hG_sub : G ⊆ D := fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG p hp⟩
  have hall : (Finset.univ.filter (fun σ ↦ pairOf σ ∈ D)) = Finset.univ := by
    ext σ; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun heq ↦ hz01 (σ.symm.injective heq)
  have htot : Fintype.card (Equiv.Perm (Fin N)) = D.card * (fib (z0, z1)).card := by
    have h := hsum_set D Finset.Subset.rfl
    rw [hall, Finset.card_univ] at h
    exact h
  have hDcard : D.card = N * (N - 1) := by
    have hdiag : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N := by
      have heq : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin N ↦ (i, i)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hsum : D.card + (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N * N := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N × Fin N))) (p := fun p ↦ p.1 ≠ p.2)
      simp only [ne_eq, not_not, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      exact h1
    rw [hdiag] at hsum
    have hmul : N * (N - 1) + N = N * N := by
      cases N with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  rw [hsum_set G hG_sub, htot, hDcard]
  push_cast
  have hFne : ((fib (z0, z1)).card : ℝ) ≠ 0 := by exact_mod_cast hF_pos.ne'
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - 1 ≠ 0)
  field_simp [hFne, hNne, hN1ne]

/-- Exact split of `permuteList (romBadInst I₁ I₂ I₃ M) σ` around the arrival positions of `I₂`
and `I₃`. -/
public theorem permuteList_romBadInst_split (I₁ I₂ I₃ : HalfOpenInterval) (M : ℕ)
    (σ : Equiv.Perm (Fin (romBadInst I₁ I₂ I₃ M).length)) :
    let N := (romBadInst I₁ I₂ I₃ M).length
    have hN : N = M + 2 := length_romBadInst I₁ I₂ I₃ M
    let p₂ := (σ.symm ⟨0, by omega⟩).1
    let p₃ := (σ.symm ⟨1, by omega⟩).1
    (p₂ < p₃ →
      permuteList (romBadInst I₁ I₂ I₃ M) σ =
        List.replicate p₂ I₁ ++ [I₂] ++ List.replicate (p₃ - p₂ - 1) I₁ ++ [I₃] ++
          List.replicate (M + 1 - p₃) I₁) ∧
    (p₃ < p₂ →
      permuteList (romBadInst I₁ I₂ I₃ M) σ =
        List.replicate p₃ I₁ ++ [I₃] ++ List.replicate (p₂ - p₃ - 1) I₁ ++ [I₂] ++
          List.replicate (M + 1 - p₂) I₁) := by
  dsimp only
  have hN : (romBadInst I₁ I₂ I₃ M).length = M + 2 := length_romBadInst I₁ I₂ I₃ M
  let z0 : Fin (romBadInst I₁ I₂ I₃ M).length := ⟨0, by omega⟩
  let z1 : Fin (romBadInst I₁ I₂ I₃ M).length := ⟨1, by omega⟩
  set p₂ : ℕ := (σ.symm z0).1
  set p₃ : ℕ := (σ.symm z1).1
  have hp₂ : p₂ < M + 2 := hN ▸ (σ.symm z0).2
  have hp₃ : p₃ < M + 2 := hN ▸ (σ.symm z1).2
  have hget : ∀ (i : ℕ) (hi : i < (permuteList (romBadInst I₁ I₂ I₃ M) σ).length),
      (permuteList (romBadInst I₁ I₂ I₃ M) σ)[i] =
        if i = p₂ then I₂ else if i = p₃ then I₃ else I₁ := by
    intro i hi
    rw [getElem_permuteList]
    have hi' : i < (romBadInst I₁ I₂ I₃ M).length := by simpa using hi
    change (I₂ :: I₃ :: List.replicate M I₁)[(σ ⟨i, hi'⟩).1] =
      if i = p₂ then I₂ else if i = p₃ then I₃ else I₁
    by_cases h2 : i = p₂
    · have hfi : (⟨i, hi'⟩ : Fin (romBadInst I₁ I₂ I₃ M).length) = σ.symm z0 := Fin.ext h2
      have hσ : σ ⟨i, hi'⟩ = z0 := by rw [hfi, Equiv.apply_symm_apply]
      have hval : (σ ⟨i, hi'⟩).1 = 0 := congrArg Fin.val hσ
      have hrhs : (if i = p₂ then I₂ else if i = p₃ then I₃ else I₁) = I₂ := by simp [h2]
      rw [hrhs]
      simp only [hval, List.getElem_cons_zero]
    · by_cases h3 : i = p₃
      · have hfi : (⟨i, hi'⟩ : Fin (romBadInst I₁ I₂ I₃ M).length) = σ.symm z1 := Fin.ext h3
        have hσ : σ ⟨i, hi'⟩ = z1 := by rw [hfi, Equiv.apply_symm_apply]
        have hval : (σ ⟨i, hi'⟩).1 = 1 := congrArg Fin.val hσ
        have hrhs : (if i = p₂ then I₂ else if i = p₃ then I₃ else I₁) = I₃ := by
          simp only [h2, ↓reduceIte]; simp [h3]
        rw [hrhs]
        simp only [hval, List.getElem_cons_succ, List.getElem_cons_zero]
      · have hne0 : (σ ⟨i, hi'⟩).1 ≠ 0 := by
          intro h0
          have hσ : σ ⟨i, hi'⟩ = z0 := Fin.ext h0
          have hfi : (⟨i, hi'⟩ : Fin (romBadInst I₁ I₂ I₃ M).length) = σ.symm z0 := by
            rw [← hσ, Equiv.symm_apply_apply]
          exact h2 (congrArg Fin.val hfi)
        have hne1 : (σ ⟨i, hi'⟩).1 ≠ 1 := by
          intro h1
          have hσ : σ ⟨i, hi'⟩ = z1 := Fin.ext h1
          have hfi : (⟨i, hi'⟩ : Fin (romBadInst I₁ I₂ I₃ M).length) = σ.symm z1 := by
            rw [← hσ, Equiv.symm_apply_apply]
          exact h3 (congrArg Fin.val hfi)
        obtain ⟨k, hk⟩ : ∃ k, (σ ⟨i, hi'⟩).1 = k + 2 := ⟨(σ ⟨i, hi'⟩).1 - 2, by omega⟩
        have hrhs : (if i = p₂ then I₂ else if i = p₃ then I₃ else I₁) = I₁ := by simp [h2, h3]
        rw [hrhs]
        simp only [hk, List.getElem_cons_succ, List.getElem_replicate]
  constructor
  · intro hlt
    apply List.ext_getElem
    · simp only [length_permuteList, hN, List.length_append, List.length_replicate,
        List.length_singleton]; omega
    · intro i hi1 hi2
      rw [hget i hi1]
      by_cases hc1 : i < p₂
      · have hne2 : i ≠ p₂ := by omega
        have hne3 : i ≠ p₃ := by omega
        simp only [hne2, hne3, ↓reduceIte, List.append_assoc]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      · by_cases hc2 : i = p₂
        · subst hc2
          simp only [↓reduceIte, List.append_assoc]
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]
          simp
        · by_cases hc3 : i < p₃
          · have hne3 : i ≠ p₃ := by omega
            simp only [hc2, hne3, ↓reduceIte, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          · by_cases hc4 : i = p₃
            · subst hc4
              simp only [hc2, ↓reduceIte, List.append_assoc]
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp),
                List.getElem_append_left (by simp)]
              simp
            · simp only [hc2, hc4, ↓reduceIte, List.append_assoc]
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
  · intro hlt
    apply List.ext_getElem
    · simp only [length_permuteList, hN, List.length_append, List.length_replicate,
        List.length_singleton]; omega
    · intro i hi1 hi2
      rw [hget i hi1]
      by_cases hc1 : i < p₃
      · have hne2 : i ≠ p₂ := by omega
        have hne3 : i ≠ p₃ := by omega
        simp only [hne2, hne3, ↓reduceIte, List.append_assoc]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      · by_cases hc2 : i = p₃
        · subst hc2
          have hne2 : p₃ ≠ p₂ := by omega
          simp only [hne2, ↓reduceIte, List.append_assoc]
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]
          simp
        · by_cases hc3 : i < p₂
          · have hne2 : i ≠ p₂ := by omega
            simp only [hne2, hc2, ↓reduceIte, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          · by_cases hc4 : i = p₂
            · subst hc4
              simp only [↓reduceIte, List.append_assoc]
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp),
                List.getElem_append_left (by simp)]
              simp
            · simp only [hc4, hc2, ↓reduceIte, List.append_assoc]
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp

/-- Repeated identical arrivals of `I` leave singleton `{I}` invariant under any `DetMemAlg`. -/
public theorem runFrom_replicate_singleton (A : DetMemAlg) (I : HalfOpenInterval) (m : ℕ) :
    A.runFrom {I} (List.replicate m I) = {I} := by
  induction m with
  | zero => simp [DetMemAlg.runFrom_nil]
  | succ k ih =>
    rw [List.replicate_succ, DetMemAlg.runFrom_cons, A.step_singleton_self I, ih]

/-- Counting bound: the fraction of permutations of `romBadInst I₁ I₂ I₃ M` whose positions
`(p₂, p₃)` satisfy `0 < p₂ ∧ p₂ < M + 1 ∧ 0 < p₃ ∧ p₃ < M + 1 ∧ p₂ + 1 ≠ p₃ ∧ p₃ + 1 ≠ p₂`
is at least `1 - 6 / (M + 2)`. -/
private theorem rom_sep_fraction_ge (M : ℕ) :
    let N := M + 2
    let z0 : Fin N := ⟨0, by omega⟩
    let z1 : Fin N := ⟨1, by omega⟩
    let G : Finset (Fin N × Fin N) :=
      Finset.univ.filter (fun p ↦ p.1 ≠ p.2 ∧ 0 < p.1.1 ∧ p.1.1 < M + 1 ∧
        0 < p.2.1 ∧ p.2.1 < M + 1 ∧ p.1.1 + 1 ≠ p.2.1 ∧ p.2.1 + 1 ≠ p.1.1)
    1 - 6 / (N : ℝ) ≤
      (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
        (fun σ ↦ (σ.symm z0, σ.symm z1) ∈ G)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  classical
  dsimp only
  let N := M + 2
  have hN : 2 ≤ N := by omega
  let z0 : Fin N := ⟨0, by omega⟩
  let z1 : Fin N := ⟨1, by omega⟩
  let D : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  let G : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun p ↦ p.1 ≠ p.2 ∧ 0 < p.1.1 ∧ p.1.1 < M + 1 ∧
      0 < p.2.1 ∧ p.2.1 < M + 1 ∧ p.1.1 + 1 ≠ p.2.1 ∧ p.2.1 + 1 ≠ p.1.1)
  rw [perm_pair_fraction hN G (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)]
  have hDcard : D.card = N * (N - 1) := by
    have hdiag : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N := by
      have heq : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin N ↦ (i, i)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hsum : D.card + (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N * N := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N × Fin N))) (p := fun p ↦ p.1 ≠ p.2)
      simp only [ne_eq, not_not, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      exact h1
    rw [hdiag] at hsum
    have hmul : N * (N - 1) + N = N * N := by
      cases N with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  -- Bound the bad pairs `D \ G` by `6 * (N - 1)`.
  let B1 := D.filter (fun p ↦ p.1.1 = 0)
  let B2 := D.filter (fun p ↦ p.1.1 = M + 1)
  let B3 := D.filter (fun p ↦ p.2.1 = 0)
  let B4 := D.filter (fun p ↦ p.2.1 = M + 1)
  let B5 := D.filter (fun p ↦ p.1.1 + 1 = p.2.1)
  let B6 := D.filter (fun p ↦ p.2.1 + 1 = p.1.1)
  have hcov : D \ G ⊆ B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ (B5 ∪ B6)))) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    rcases hp with ⟨hpD, hpG⟩
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpD).2
    have h1lt : p.1.1 < M + 2 := p.1.2
    have h2lt : p.2.1 < M + 2 := p.2.2
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hpG
    simp only [Finset.mem_union, B1, B2, B3, B4, B5, B6, Finset.mem_filter, hpD, true_and]
    by_contra hnone
    push Not at hnone
    exact hpG ⟨hne, by omega, by omega, by omega, by omega, hnone.2.2.2.2.1, hnone.2.2.2.2.2⟩
  have hcard_fst : ∀ k : ℕ, (D.filter (fun p ↦ p.1.1 = k)).card ≤ N - 1 := by
    intro k
    by_cases hk : k < N
    · have hsub : D.filter (fun p ↦ p.1.1 = k) ⊆
          (Finset.univ.erase ⟨k, hk⟩).image (fun j : Fin N ↦ (⟨k, hk⟩, j)) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_image]
        refine ⟨p.2, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq; apply (Finset.mem_filter.mp hp.1).2
          exact Fin.ext (hp.2.trans (congrArg Fin.val heq).symm)
        · exact Prod.ext (Fin.ext hp.2.symm) rfl
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
      simp [Finset.card_erase_of_mem]
    · have hempty : D.filter (fun p ↦ p.1.1 = k) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ heq; exact hk (heq ▸ p.1.2)
      rw [hempty]; simp
  have hcard_snd : ∀ k : ℕ, (D.filter (fun p ↦ p.2.1 = k)).card ≤ N - 1 := by
    intro k
    by_cases hk : k < N
    · have hsub : D.filter (fun p ↦ p.2.1 = k) ⊆
          (Finset.univ.erase ⟨k, hk⟩).image (fun i : Fin N ↦ (i, ⟨k, hk⟩)) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_image]
        refine ⟨p.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq; apply (Finset.mem_filter.mp hp.1).2
          exact Fin.ext ((congrArg Fin.val heq).trans hp.2.symm)
        · exact Prod.ext rfl (Fin.ext hp.2.symm)
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
      simp [Finset.card_erase_of_mem]
    · have hempty : D.filter (fun p ↦ p.2.1 = k) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ heq; exact hk (heq ▸ p.2.2)
      rw [hempty]; simp
  have hcard_adj1 : B5.card ≤ N - 1 := by
    have hinj : Set.InjOn (fun p : Fin N × Fin N ↦ p.1) (B5 : Set (Fin N × Fin N)) := by
      intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hval : p.1.1 = q.1.1 := congrArg Fin.val heq
      exact Prod.ext heq (Fin.ext (by omega))
    have hsub : B5.image Prod.fst ⊆ Finset.univ.erase ⟨N - 1, by omega⟩ := by
      intro i hi
      rw [Finset.mem_image] at hi
      rcases hi with ⟨p, hp, rfl⟩
      have hp' := (Finset.mem_filter.mp hp).2
      have h2lt : p.2.1 < N := p.2.2
      exact Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
        Finset.mem_univ _⟩
    rw [← Finset.card_image_of_injOn hinj]
    refine le_trans (Finset.card_le_card hsub) ?_
    simp [Finset.card_erase_of_mem]
  have hcard_adj2 : B6.card ≤ N - 1 := by
    have hinj : Set.InjOn (fun p : Fin N × Fin N ↦ p.2) (B6 : Set (Fin N × Fin N)) := by
      intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hval : p.2.1 = q.2.1 := congrArg Fin.val heq
      exact Prod.ext (Fin.ext (by omega)) heq
    have hsub : B6.image Prod.snd ⊆ Finset.univ.erase ⟨N - 1, by omega⟩ := by
      intro i hi
      rw [Finset.mem_image] at hi
      rcases hi with ⟨p, hp, rfl⟩
      have hp' := (Finset.mem_filter.mp hp).2
      have h1lt : p.1.1 < N := p.1.2
      exact Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
        Finset.mem_univ _⟩
    rw [← Finset.card_image_of_injOn hinj]
    refine le_trans (Finset.card_le_card hsub) ?_
    simp [Finset.card_erase_of_mem]
  have hbad_le : (D \ G).card ≤ 6 * (N - 1) := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le B1 (B2 ∪ (B3 ∪ (B4 ∪ (B5 ∪ B6))))
    have h3 := Finset.card_union_le B2 (B3 ∪ (B4 ∪ (B5 ∪ B6)))
    have h4 := Finset.card_union_le B3 (B4 ∪ (B5 ∪ B6))
    have h5 := Finset.card_union_le B4 (B5 ∪ B6)
    have h6 := Finset.card_union_le B5 B6
    have hb1 : B1.card ≤ N - 1 := hcard_fst 0
    have hb2 : B2.card ≤ N - 1 := hcard_fst (M + 1)
    have hb3 : B3.card ≤ N - 1 := hcard_snd 0
    have hb4 : B4.card ≤ N - 1 := hcard_snd (M + 1)
    omega
  have hG_sub : G ⊆ D := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  have hG_ge : N * (N - 1) ≤ G.card + 6 * (N - 1) := by
    have hsd : (D \ G).card = D.card - G.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hG_sub]
    have hGle : G.card ≤ D.card := Finset.card_le_card hG_sub
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hG_ge_r : (N : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ (G.card : ℝ) + 6 * ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast hG_ge
  rw [le_div_iff₀ (mul_pos hNpos hN1pos)]
  have h1 : (1 - 6 / (N : ℝ)) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) =
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) - 6 * ((N - 1 : ℕ) : ℝ) := by
    field_simp [ne_of_gt hNpos]
  linarith

/-- Master driver for Section 5 lower bounds: whenever `I₁, I₂, I₃` all have length `L`, `I₂` and
`I₃` are disjoint, `I₁` conflicts with both, and for every `a ≥ 1, b ≥ 1, c ≥ 1` both separated
orders `I₁^a · I₂ · I₁^b · I₃ · I₁^c` and `I₁^a · I₃ · I₁^b · I₂ · I₁^c` yield `|ALG| ≤ 1`,
`A` is forced to competitive ratio at least `2` (both in expectation and w.h.p.). -/
public theorem rom_force_cr_2_of_sep {A : DetMemAlg} {L : ℝ} {I₁ I₂ I₃ : HalfOpenInterval}
    (h1 : I₁.length = L) (h2 : I₂.length = L) (h3 : I₃.length = L)
    (h12 : I₁.Conflicts I₂) (h13 : I₁.Conflicts I₃) (h23 : ¬ I₂.Conflicts I₃)
    (hsep1 : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      (A.run (List.replicate a I₁ ++ [I₂] ++ List.replicate b I₁ ++ [I₃] ++
        List.replicate c I₁)).card ≤ 1)
    (hsep2 : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      (A.run (List.replicate a I₁ ++ [I₃] ++ List.replicate b I₁ ++ [I₂] ++
        List.replicate c I₁)).card ≤ 1) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      optSize inst = 2 ∧
      ENNReal.ofReal p ≤ (randomOrderPMF A inst).toOuterMeasure {S | S.card ≤ 1}) := by
  classical
  have hmain : ∀ M : ℕ,
      let inst := romBadInst I₁ I₂ I₃ M
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧ optSize inst = 2 ∧
      ENNReal.ofReal (1 - 6 / ((M + 2 : ℕ) : ℝ)) ≤
        (randomOrderPMF A inst).toOuterMeasure {S | S.card ≤ 1} ∧
      randomOrderExpectedSize A inst ≤ 1 + (6 / ((M + 2 : ℕ) : ℝ)) * 2 := by
    intro M
    let inst := romBadInst I₁ I₂ I₃ M
    have hN : inst.length = M + 2 := length_romBadInst I₁ I₂ I₃ M
    let eFin : Fin inst.length ≃ Fin (M + 2) := finCongr hN
    let ePerm : Equiv.Perm (Fin inst.length) ≃ Equiv.Perm (Fin (M + 2)) :=
      Equiv.permCongr eFin
    let z0 : Fin (M + 2) := ⟨0, by omega⟩
    let z1 : Fin (M + 2) := ⟨1, by omega⟩
    let Gpair : Finset (Fin (M + 2) × Fin (M + 2)) :=
      Finset.univ.filter (fun p ↦ p.1 ≠ p.2 ∧ 0 < p.1.1 ∧ p.1.1 < M + 1 ∧
        0 < p.2.1 ∧ p.2.1 < M + 1 ∧ p.1.1 + 1 ≠ p.2.1 ∧ p.2.1 + 1 ≠ p.1.1)
    let GpermM : Finset (Equiv.Perm (Fin (M + 2))) :=
      Finset.univ.filter (fun σ ↦ (σ.symm z0, σ.symm z1) ∈ Gpair)
    let G : Finset (Equiv.Perm (Fin inst.length)) :=
      Finset.univ.filter (fun σ ↦ ePerm σ ∈ GpermM)
    have hGcard : G.card = GpermM.card := by
      refine Finset.card_bij (fun σ _ ↦ ePerm σ) ?_ ?_ ?_
      · intro σ hσ; exact (Finset.mem_filter.mp hσ).2
      · intro σ₁ _ σ₂ _ h; exact ePerm.injective h
      · intro τ hτ; exact ⟨ePerm.symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτ]⟩,
          by simp⟩
    have hFcard : Fintype.card (Equiv.Perm (Fin inst.length)) =
        Fintype.card (Equiv.Perm (Fin (M + 2))) := Fintype.card_congr ePerm
    have hfrac : 1 - 6 / ((M + 2 : ℕ) : ℝ) ≤
        (G.card : ℝ) / (Fintype.card (Equiv.Perm (Fin inst.length)) : ℝ) := by
      rw [hGcard, hFcard]
      exact rom_sep_fraction_ge M
    have hG_ok : ∀ σ ∈ G, (A.run (permuteList inst σ)).card ≤ 1 := by
      intro σ hσ
      have hτ : ePerm σ ∈ GpermM := (Finset.mem_filter.mp hσ).2
      have hp : ((ePerm σ).symm z0, (ePerm σ).symm z1) ∈ Gpair := (Finset.mem_filter.mp hτ).2
      simp only [Gpair, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hne, hp2_lo, hp2_hi, hp3_lo, hp3_hi, hsep_12, hsep_21⟩ := hp
      have hval0 : ((ePerm σ).symm z0).1 = (σ.symm ⟨0, by omega⟩).1 := by
        have h1 : eFin.symm z0 = ⟨0, by omega⟩ := Fin.ext (by simp [eFin, z0])
        change (eFin (σ.symm (eFin.symm z0))).1 = (σ.symm ⟨0, by omega⟩).1
        rw [h1]; simp [eFin]
      have hval1 : ((ePerm σ).symm z1).1 = (σ.symm ⟨1, by omega⟩).1 := by
        have h1 : eFin.symm z1 = ⟨1, by omega⟩ := Fin.ext (by simp [eFin, z1])
        change (eFin (σ.symm (eFin.symm z1))).1 = (σ.symm ⟨1, by omega⟩).1
        rw [h1]; simp [eFin]
      rw [hval0] at hp2_lo hp2_hi hsep_12 hsep_21
      rw [hval1] at hp3_lo hp3_hi hsep_12 hsep_21
      have hne_val : (σ.symm ⟨0, by omega⟩).1 ≠ (σ.symm ⟨1, by omega⟩).1 := by
        intro heq; apply hne; exact Fin.ext (by rw [hval0, hval1, heq])
      obtain ⟨hsp1, hsp2⟩ := permuteList_romBadInst_split I₁ I₂ I₃ M σ
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · rw [hsp1 hlt]
        exact hsep1 _ _ _ (by omega) (by omega) (by omega)
      · rw [hsp2 hgt]
        exact hsep2 _ _ _ (by omega) (by omega) (by omega)
    have hlen_all : ∀ I ∈ inst, I.length = L := by
      intro I hI
      simp only [inst, romBadInst, List.mem_cons, List.mem_replicate] at hI
      rcases hI with rfl | rfl | ⟨_, rfl⟩ <;> assumption
    have hopt2 : optSize inst = 2 := optSize_romBadInst h12 h13 h23 M
    refine ⟨numDistinctLengths_romBadInst h1 h2 h3 M, hlen_all, hopt2, ?_, ?_⟩
    · exact le_trans (ENNReal.ofReal_le_ofReal hfrac) (randomOrderProb_ge_of_subset A inst hG_ok)
    · have hexp := randomOrderExpectedSize_le_of_good_event A inst hG_ok
      rw [hopt2] at hexp
      push_cast at hexp
      linarith
  constructor
  · intro c hc
    by_cases hc0 : c ≤ 0
    · obtain ⟨hnd, hlen, hopt, _, _⟩ := hmain 1
      refine ⟨romBadInst I₁ I₂ I₃ 1, hnd, hlen, ?_⟩
      have hexp0 : 0 ≤ randomOrderExpectedSize A (romBadInst I₁ I₂ I₃ 1) := expectedCard_nonneg _
      have hmul : c * randomOrderExpectedSize A (romBadInst I₁ I₂ I₃ 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc0 hexp0
      rw [hopt]; push_cast; linarith
    · push Not at hc0
      obtain ⟨M, hM⟩ := exists_nat_gt (12 * c / (2 - c))
      obtain ⟨hnd, hlen, hopt, _, hexp⟩ := hmain M
      refine ⟨romBadInst I₁ I₂ I₃ M, hnd, hlen, ?_⟩
      rw [hopt]; push_cast
      have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
      have hgap : 0 < 2 - c := by linarith
      have hlt : 12 * c < (2 - c) * ((M + 2 : ℕ) : ℝ) := by
        have h1 : 12 * c < (M : ℝ) * (2 - c) := (div_lt_iff₀ hgap).mp hM
        push_cast; nlinarith
      have h12 : c * (6 / ((M + 2 : ℕ) : ℝ) * 2) < 2 - c := by
        have hrew : c * (6 / ((M + 2 : ℕ) : ℝ) * 2) = 12 * c / ((M + 2 : ℕ) : ℝ) := by ring
        rw [hrew, div_lt_iff₀ hM2_pos]
        linarith
      nlinarith
  · intro p hp
    obtain ⟨M, hM⟩ := exists_nat_gt (6 / (1 - p))
    obtain ⟨hnd, hlen, hopt, hprob, _⟩ := hmain M
    refine ⟨romBadInst I₁ I₂ I₃ M, hnd, hlen, hopt, ?_⟩
    have hgap : 0 < 1 - p := by linarith
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have hlt : 6 / ((M + 2 : ℕ) : ℝ) ≤ 1 - p := by
      rw [div_le_iff₀ hM2_pos]
      have h1 : 6 < (M : ℝ) * (1 - p) := (div_lt_iff₀ hgap).mp hM
      push_cast; nlinarith
    exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hprob

/-! ### Lemmas 5.1 & 5.2: Always-Replace & Never-Replace Algorithms (`main.tex:681-693`) -/

/-- Always-replace algorithm on length-`L` intervals (`main.tex:679`): whenever an arriving
length-`L` interval conflicts with at least one interval currently in `S`, it is accepted
(replacing all conflicting intervals). -/
public def IsAlwaysReplace (A : DetMemAlg) (L : ℝ) : Prop :=
  ∀ (S : Finset HalfOpenInterval) (I : HalfOpenInterval),
    IsFeasible S → (∀ J ∈ S, J.length = L) → I.length = L →
    (∃ J ∈ S, J.Conflicts I) → A.accept I S = true

/-- Characterization of `IsAlwaysReplace`. -/
public theorem isAlwaysReplace_iff (A : DetMemAlg) (L : ℝ) :
    IsAlwaysReplace A L ↔
      ∀ (S : Finset HalfOpenInterval) (I : HalfOpenInterval),
        IsFeasible S → (∀ J ∈ S, J.length = L) → I.length = L →
        (∃ J ∈ S, J.Conflicts I) → A.accept I S = true := by
  constructor <;> intro h S I hS hlen hl hc <;> exact h S I hS hlen hl hc

/-- Never-replace algorithm on length-`L` intervals (`main.tex:679`): never accepts an arriving
length-`L` interval that conflicts with any interval currently in `S`. -/
public def IsNeverReplace (A : DetMemAlg) (L : ℝ) : Prop :=
  ∀ (S : Finset HalfOpenInterval) (I : HalfOpenInterval),
    IsFeasible S → (∀ J ∈ S, J.length = L) → I.length = L →
    (∃ J ∈ S, J.Conflicts I) → A.accept I S = false

/-- Characterization of `IsNeverReplace`. -/
public theorem isNeverReplace_iff (A : DetMemAlg) (L : ℝ) :
    IsNeverReplace A L ↔
      ∀ (S : Finset HalfOpenInterval) (I : HalfOpenInterval),
        IsFeasible S → (∀ J ∈ S, J.length = L) → I.length = L →
        (∃ J ∈ S, J.Conflicts I) → A.accept I S = false := by
  constructor <;> intro h S I hS hlen hl hc <;> exact h S I hS hlen hl hc

/-- Concrete central interval `I₁ = [0, L)` in the 3-interval random-order configuration. -/
public noncomputable def cfgI1 (L : ℝ) (hL : 0 < L) : HalfOpenInterval := ⟨0, L, hL⟩

/-- Concrete left-conflicting neighbor `I₂ = [α - L, α)` of length `L` and overlap `α` with
`cfgI1 L hL`. -/
public noncomputable def cfgI2 (L α : ℝ) (hL : 0 < L) : HalfOpenInterval :=
  ⟨α - L, α, by linarith⟩

/-- Concrete right-conflicting neighbor `I₃ = [L - β, 2L - β)` of length `L` and overlap `β` with
`cfgI1 L hL`. -/
public noncomputable def cfgI3 (L β : ℝ) (hL : 0 < L) : HalfOpenInterval :=
  ⟨L - β, 2 * L - β, by linarith⟩

/-- Geometric properties (lengths, one-sided conflicts, overlaps, and disjointness of `I₂, I₃`)
of the 3-interval configuration `(cfgI1, cfgI2, cfgI3)`. -/
public theorem cfg_props {L α β : ℝ} (hL : 0 < L)
    (hα0 : 0 < α) (hαL : α < L) (hβ0 : 0 < β) (hβL : β < L) (hsum : α + β ≤ L) :
    let I₁ := cfgI1 L hL
    let I₂ := cfgI2 L α hL
    let I₃ := cfgI3 L β hL
    I₁.length = L ∧ I₂.length = L ∧ I₃.length = L ∧
    I₁.LeftConflict I₂ ∧ I₁.overlap I₂ = α ∧
    I₁.RightConflict I₃ ∧ I₁.overlap I₃ = β ∧
    I₁.Conflicts I₂ ∧ I₁.Conflicts I₃ ∧ ¬ I₂.Conflicts I₃ := by
  dsimp only
  have hl1 : (cfgI1 L hL).length = L := by rw [HalfOpenInterval.length_eq]; unfold cfgI1; ring
  have hl2 : (cfgI2 L α hL).length = L := by rw [HalfOpenInterval.length_eq]; unfold cfgI2; ring
  have hl3 : (cfgI3 L β hL).length = L := by rw [HalfOpenInterval.length_eq]; unfold cfgI3; ring
  have hlc : (cfgI1 L hL).LeftConflict (cfgI2 L α hL) := by
    rw [HalfOpenInterval.leftConflict_iff]; unfold cfgI1 cfgI2; exact ⟨by linarith, hα0, hαL⟩
  have hrc : (cfgI1 L hL).RightConflict (cfgI3 L β hL) := by
    rw [HalfOpenInterval.rightConflict_iff]; unfold cfgI1 cfgI3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hov2 : (cfgI1 L hL).overlap (cfgI2 L α hL) = α := by
    rw [HalfOpenInterval.overlap_of_leftConflict hlc]; unfold cfgI1 cfgI2; ring
  have hov3 : (cfgI1 L hL).overlap (cfgI3 L β hL) = β := by
    rw [HalfOpenInterval.overlap_of_rightConflict hrc]; unfold cfgI1 cfgI3; ring
  have hc12 : (cfgI1 L hL).Conflicts (cfgI2 L α hL) :=
    ((HalfOpenInterval.partialConflict_iff _ _).mpr (Or.inl hlc)).conflicts
  have hc13 : (cfgI1 L hL).Conflicts (cfgI3 L β hL) :=
    ((HalfOpenInterval.partialConflict_iff _ _).mpr (Or.inr hrc)).conflicts
  have hdisj : ¬ (cfgI2 L α hL).Conflicts (cfgI3 L β hL) :=
    HalfOpenInterval.not_conflicts_of_finish_le_start (by unfold cfgI2 cfgI3; linarith)
  exact ⟨hl1, hl2, hl3, hlc, hov2, hrc, hov3, hc12, hc13, hdisj⟩

/-- If `A` rejects a length-`L` interval `I₁` into `∅`, then the singleton instance `[I₁]` forces
random-order competitive ratio `≥ 2` (in fact `∞`) both in expectation and with probability `1`. -/
public theorem rom_reject_empty_cr_2 {A : DetMemAlg} {L : ℝ} {I₁ : HalfOpenInterval}
    (hl1 : I₁.length = L) (hrej0 : A.accept I₁ ∅ = false) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  classical
  have hrun1 : ∀ σ : Equiv.Perm (Fin [I₁].length), A.run (permuteList [I₁] σ) = ∅ := by
    intro σ
    have hperm : permuteList [I₁] σ = [I₁] := by
      apply List.ext_getElem (by simp)
      intro i hi1 _
      have hi0 : i = 0 := by simp at hi1; omega
      subst hi0
      rw [getElem_permuteList]
      have h0 : (σ ⟨0, by simp⟩).1 = 0 := by
        have hlt : (σ ⟨0, by simp⟩).1 < 1 := (σ ⟨0, by simp⟩).2
        exact Nat.lt_one_iff.mp hlt
      change [I₁][(σ ⟨0, by simp⟩).1] = [I₁][0]
      simp only [h0]
    rw [hperm, DetMemAlg.run_eq, DetMemAlg.runFrom_cons, A.step_of_accept_false hrej0,
      DetMemAlg.runFrom_nil]
  have hopt1 : optSize [I₁] = 1 := by
    apply le_antisymm
    · obtain ⟨S, hS, hcard⟩ := exists_opt_isFeasibleFor [I₁]
      rw [← hcard]
      have hsub : S ⊆ {I₁} := fun J hJ ↦
        Finset.mem_singleton.mpr (List.mem_singleton.mp (hS.mem hJ))
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hfe : IsFeasibleFor [I₁] {I₁} :=
        IsFeasibleFor.mk (fun J hJ ↦ List.mem_singleton.mpr (Finset.mem_singleton.mp hJ))
          (isFeasible_singleton _)
      have h := card_le_optSize_of_isFeasibleFor hfe
      simpa using h
  have hlen1 : numDistinctLengths [I₁] = 1 := by
    have hs : distinctLengths [I₁] = {L} := by
      ext x; rw [mem_distinctLengths_iff, Finset.mem_singleton]
      exact ⟨fun ⟨I, hI, hEq⟩ ↦ hEq ▸ (List.mem_singleton.mp hI) ▸ hl1,
        fun h ↦ ⟨I₁, List.mem_singleton_self _, h ▸ hl1⟩⟩
    rw [numDistinctLengths_eq, hs, Finset.card_singleton]
  have hallL : ∀ I ∈ ([I₁] : List HalfOpenInterval), I.length = L := by
    intro I hI; rw [List.mem_singleton.mp hI]; exact hl1
  constructor
  · intro c _
    refine ⟨[I₁], hlen1, hallL, ?_⟩
    have hexp0 : randomOrderExpectedSize A [I₁] = 0 := by
      rw [randomOrderExpectedSize_eq_avg]
      simp [hrun1]
    rw [hexp0, hopt1]; norm_num
  · intro p hp
    refine ⟨[I₁], hlen1, hallL, by omega, ?_⟩
    have hprob1 := randomOrderProb_ge_of_subset A [I₁]
      (P := fun S ↦ 2 * S.card ≤ optSize [I₁])
      (G := Finset.univ)
      (fun σ _ ↦ by rw [hrun1 σ]; simp)
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin [I₁].length)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hdiv1 : ((Finset.univ : Finset (Equiv.Perm (Fin [I₁].length))).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin [I₁].length)) : ℝ) = 1 := by
      rw [Finset.card_univ, div_self (ne_of_gt hcard_pos)]
    rw [hdiv1] at hprob1
    exact le_trans (ENNReal.ofReal_le_ofReal (le_of_lt hp)) hprob1

/-- Lemma 5.1 (`main.tex:681-686`): every always-replace algorithm has random-order competitive
ratio at least `2` on single-length instances (both in expectation and w.h.p.). -/
public theorem lemma_always_replace_cr_2 {A : DetMemAlg} {L : ℝ} (hL : 0 < L)
    (hAR : IsAlwaysReplace A L) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  let I₁ := cfgI1 L hL
  let I₂ := cfgI2 L (L / 4) hL
  let I₃ := cfgI3 L (L / 4) hL
  obtain ⟨hl1, hl2, hl3, _, _, _, _, h12, h13, h23⟩ :=
    cfg_props hL (α := L / 4) (β := L / 4) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  by_cases hacc0 : A.accept I₁ ∅ = true
  · have hstep0 : A.step ∅ I₁ = {I₁} := by
      rw [A.step_of_accept_true hacc0]
      ext J; rw [mem_takeInterval_iff, Finset.mem_singleton]; simp
    have hstep_ne : ∀ (S : Finset HalfOpenInterval) (x : HalfOpenInterval),
        S.Nonempty → (A.step S x).Nonempty := by
      intro S x hS
      by_cases hacc : A.accept x S = true
      · rw [A.step_of_accept_true hacc]
        exact ⟨x, (mem_takeInterval_iff S x x).mpr (Or.inl rfl)⟩
      · rw [A.step_of_accept_false (Bool.eq_false_iff.mpr hacc)]
        exact hS
    have hrunFrom_ne : ∀ (S : Finset HalfOpenInterval) (xs : List HalfOpenInterval),
        S.Nonempty → (A.runFrom S xs).Nonempty := by
      intro S xs hS
      induction xs generalizing S with
      | nil => simpa [DetMemAlg.runFrom_nil] using hS
      | cons x rest ih =>
        rw [DetMemAlg.runFrom_cons]
        exact ih _ (hstep_ne S x hS)
    have hfinal : ∀ (a : ℕ) (tail : List HalfOpenInterval), 1 ≤ a →
        (∀ I ∈ tail, I = I₁ ∨ I = I₂ ∨ I = I₃) →
        ∀ c : ℕ, 1 ≤ c →
          (A.run ((List.replicate a I₁ ++ tail) ++ List.replicate c I₁)).card ≤ 1 := by
      intro a tail ha htail c hc
      set xs := List.replicate a I₁ ++ tail
      have hxs : ∀ I ∈ xs, I = I₁ ∨ I = I₂ ∨ I = I₃ := by
        intro I hI
        rw [List.mem_append, List.mem_replicate] at hI
        rcases hI with ⟨_, rfl⟩ | ht
        · exact Or.inl rfl
        · exact htail I ht
      have hne_xs : (A.run xs).Nonempty := by
        have hrep_a : List.replicate a I₁ = I₁ :: List.replicate (a - 1) I₁ := by
          cases a with
          | zero => omega
          | succ k => simp [List.replicate_succ]
        rw [DetMemAlg.run_eq, show xs = List.replicate a I₁ ++ tail from rfl, hrep_a,
          List.cons_append, DetMemAlg.runFrom_cons, hstep0]
        exact hrunFrom_ne {I₁} _ (Finset.singleton_nonempty _)
      have hrep : List.replicate c I₁ = I₁ :: List.replicate (c - 1) I₁ := by
        cases c with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [hrep, DetMemAlg.run_append, DetMemAlg.runFrom_cons]
      have hfe := A.run_isFeasibleFor xs
      have hlen_S : ∀ J ∈ A.run xs, J.length = L := by
        intro J hJ
        rcases hxs J (hfe.mem hJ) with rfl | rfl | rfl <;> assumption
      have hconf : ∃ J ∈ A.run xs, J.Conflicts I₁ := by
        obtain ⟨J₀, hJ₀⟩ := hne_xs
        refine ⟨J₀, hJ₀, ?_⟩
        rcases hxs J₀ (hfe.mem hJ₀) with rfl | rfl | rfl
        · exact HalfOpenInterval.conflicts_self I₁
        · exact h12.symm
        · exact h13.symm
      have hacc : A.accept I₁ (A.run xs) = true := hAR (A.run xs) I₁ hfe.feasible hlen_S hl1 hconf
      have hstep : A.step (A.run xs) I₁ = {I₁} := by
        rw [A.step_of_accept_true hacc]
        ext J
        rw [mem_takeInterval_iff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hJS, hnc⟩)
          · rfl
          · rcases hxs J (hfe.mem hJS) with rfl | rfl | rfl
            · exact absurd (HalfOpenInterval.conflicts_self I₁) hnc
            · exact absurd h12.symm hnc
            · exact absurd h13.symm hnc
        · rintro rfl; exact Or.inl rfl
      rw [hstep, runFrom_replicate_singleton, Finset.card_singleton]
    have hres := rom_force_cr_2_of_sep (A := A) hl1 hl2 hl3 h12 h13 h23
      (fun a b c ha _ hc ↦ by
        simp only [List.append_assoc]
        simpa [List.append_assoc] using
          hfinal a ([I₂] ++ List.replicate b I₁ ++ [I₃]) ha (by
            intro I hI
            simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
            rcases hI with (rfl | ⟨_, rfl⟩) | rfl <;> tauto) c hc)
      (fun a b c ha _ hc ↦ by
        simp only [List.append_assoc]
        simpa [List.append_assoc] using
          hfinal a ([I₃] ++ List.replicate b I₁ ++ [I₂]) ha (by
            intro I hI
            simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hI
            rcases hI with (rfl | ⟨_, rfl⟩) | rfl <;> tauto) c hc)
    refine ⟨hres.1, fun p hp ↦ ?_⟩
    obtain ⟨inst, hnd, hlen, hopt2, hprob⟩ := hres.2 p hp
    refine ⟨inst, hnd, hlen, by omega, ?_⟩
    refine le_trans hprob ((randomOrderPMF A inst).toOuterMeasure.mono ?_)
    intro S hS
    change 2 * S.card ≤ optSize inst
    change S.card ≤ 1 at hS
    omega
  · exact rom_reject_empty_cr_2 hl1 (Bool.eq_false_iff.mpr hacc0)

/-- Lemma 5.2 (`main.tex:688-693`): every never-replace algorithm has random-order competitive
ratio at least `2` on single-length instances (both in expectation and w.h.p.). -/
public theorem lemma_never_replace_cr_2 {A : DetMemAlg} {L : ℝ} (hL : 0 < L)
    (hNR : IsNeverReplace A L) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  let I₁ := cfgI1 L hL
  let I₂ := cfgI2 L (L / 4) hL
  let I₃ := cfgI3 L (L / 4) hL
  obtain ⟨hl1, hl2, hl3, _, _, _, _, h12, h13, h23⟩ :=
    cfg_props hL (α := L / 4) (β := L / 4) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  by_cases hacc0 : A.accept I₁ ∅ = true
  · have hrun_stay : ∀ (xs : List HalfOpenInterval), (∀ I ∈ xs, I = I₁ ∨ I = I₂ ∨ I = I₃) →
        A.runFrom {I₁} xs = {I₁} := by
      intro xs hxs
      induction xs with
      | nil => simp [DetMemAlg.runFrom_nil]
      | cons x rest ih =>
        rw [DetMemAlg.runFrom_cons]
        have hstep : A.step {I₁} x = {I₁} := by
          rcases hxs x List.mem_cons_self with rfl | rfl | rfl
          · exact A.step_singleton_self I₁
          · exact A.step_of_accept_false (hNR {I₁} I₂ (isFeasible_singleton _)
              (fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ hl1) hl2
              ⟨I₁, Finset.mem_singleton_self _, h12⟩)
          · exact A.step_of_accept_false (hNR {I₁} I₃ (isFeasible_singleton _)
              (fun J hJ ↦ (Finset.mem_singleton.mp hJ) ▸ hl1) hl3
              ⟨I₁, Finset.mem_singleton_self _, h13⟩)
        rw [hstep]
        exact ih (fun I hI ↦ hxs I (List.mem_cons_of_mem x hI))
    have hstep0 : A.step ∅ I₁ = {I₁} := by
      rw [A.step_of_accept_true hacc0]
      ext J; rw [mem_takeInterval_iff, Finset.mem_singleton]; simp
    have hfirst : ∀ a : ℕ, 1 ≤ a → ∀ tail : List HalfOpenInterval,
        (∀ I ∈ tail, I = I₁ ∨ I = I₂ ∨ I = I₃) →
        (A.run (List.replicate a I₁ ++ tail)).card ≤ 1 := by
      intro a ha tail htail
      have hrep : List.replicate a I₁ = I₁ :: List.replicate (a - 1) I₁ := by
        cases a with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [DetMemAlg.run_eq, hrep, List.cons_append, DetMemAlg.runFrom_cons, hstep0,
        DetMemAlg.runFrom_append, runFrom_replicate_singleton, hrun_stay tail htail,
        Finset.card_singleton]
    have hres := rom_force_cr_2_of_sep (A := A) hl1 hl2 hl3 h12 h13 h23
      (fun a b c ha _ _ ↦ by
        simp only [List.append_assoc]
        exact hfirst a ha _ (by
          intro I hI
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hI
          rcases hI with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> tauto))
      (fun a b c ha _ _ ↦ by
        simp only [List.append_assoc]
        exact hfirst a ha _ (by
          intro I hI
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hI
          rcases hI with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> tauto))
    refine ⟨hres.1, fun p hp ↦ ?_⟩
    obtain ⟨inst, hnd, hlen, hopt2, hprob⟩ := hres.2 p hp
    refine ⟨inst, hnd, hlen, by omega, ?_⟩
    refine le_trans hprob ((randomOrderPMF A inst).toOuterMeasure.mono ?_)
    intro S hS
    change 2 * S.card ≤ optSize inst
    change S.card ≤ 1 at hS
    omega
  · exact rom_reject_empty_cr_2 hl1 (Bool.eq_false_iff.mpr hacc0)


end Papers.arxiv_2303_06127

end
