module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Probabilistic Counting in
   Generalized Turnstile Models", arXiv:2310.14977, https://arxiv.org/abs/2310.14977. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2310_14977.Asymptotics
public import Papers.arxiv_2310_14977.Density
public import Papers.arxiv_2310_14977.StateCharacterization
public import Papers.arxiv_2310_14977.Turnstile
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Estimation of $F$-PCSA: Highest Position Density (Lemma 2), MGF (Lemma 3), and Theorem 2

This module formalizes Section 2.4 (`main.tex:493-618`) of Dingyu Wang, *Probabilistic Counting in
Generalized Turnstile Models* (`arXiv:2310.14977`):

* Highest index `highestIndex` ($B = \sup \{i \in \mathbb{Z} \mid S_i \ne 0\}$) and highest
  position `highestPosition` ($W = B + \Theta$) (`main.tex:495-504`).
* `highestIndex_prob_eq_nu` (`eq:b=i`, `main.tex:518-528`): conditional PMF of $B$ given $\Theta$.
* **Lemma 2** (`lem_density`, `lem_density_concrete`, `lem:density`, `main.tex:511-539`):
  probability density function of $W$ is $f_W(z) = \nu(z - \log_2(\|x\|_0 m^{-1}), 1 - |F|^{-1})$.
* **Lemma 3** (`lem_mgf`, `lem:mgf`, `main.tex:548-564`): base-2 MGF
  $\mathbb{E}[2^{t W}] = \|x\|_0^t m^{-t} \phi(t, 1 - |F|^{-1})$.
* **Theorem 2** (`thm_fpcsa`, `thm:fpcsa`, `main.tex:567-615`): unbiasedness, exact variance,
  large-$m$ asymptotics, rough relative-error bound $\sqrt{(\log^2 2) \psi_{\mathbb{V}}(|F|)} <
  \sqrt{79}$ (`eq:rough_bound`), Chebyshev $(1 \pm \epsilon)$-approximation bound
  (`fpcsa_chebyshev_bound`, `main.tex:618`), and the concrete end-to-end realization
  (`fpcsa_concrete_realization`) on $m \ge 3$ i.i.d. copies of `subsketchMeasure`.
-/

public section

namespace Papers.arxiv_2310_14977

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal

/-! ### Highest Index $B$, Highest Position $W$, and Lemma 2 (`lem:density`) -/

section HighestIndexAndDensity

/-- The highest non-zero index $B = \sup \{i \in \mathbb{Z} \mid S_i \ne 0\}$ of a bilaterally
infinite memory state $S : \mathbb{Z} \to F$ (`main.tex:495-499`). -/
noncomputable def highestIndex {F : Type*} [Zero F] (s : ℤ → F) : ℤ :=
  sSup {i : ℤ | s i ≠ 0}

/-- The smoothed highest position $W = B + \Theta$ (`main.tex:500-504`). -/
def highestPosition {Ω : Type*} (B : Ω → ℤ) (Θ : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ (B ω : ℝ) + Θ ω

lemma highestIndex_eq_of_max {F : Type*} [Zero F] {s : ℤ → F} {i : ℤ}
    (hi : s i ≠ 0) (hgt : ∀ j : ℤ, i < j → s j = 0) :
    highestIndex s = i := by
  unfold highestIndex
  apply IsGreatest.csSup_eq
  refine ⟨hi, ?_⟩
  intro j hj
  by_contra hlt
  push Not at hlt
  exact hj (hgt j hlt)

lemma measurable_highestIndex {F : Type*} [Zero F] [MeasurableSpace F] [DiscreteMeasurableSpace F] :
    Measurable (highestIndex (F := F)) := by
  intro t _
  have hunion : highestIndex (F := F) ⁻¹' t = ⋃ i ∈ t, highestIndex (F := F) ⁻¹' {i} := by
    ext s; simp
  rw [hunion]
  refine MeasurableSet.biUnion t.to_countable fun i _ ↦ ?_
  let E : ℤ → Set (ℤ → F) := fun k ↦ {s | s k ≠ 0 ∧ ∀ j : ℤ, k < j → s j = 0}
  have hEm : ∀ k : ℤ, MeasurableSet (E k) := by
    intro k
    have h1 : MeasurableSet {s : ℤ → F | s k ≠ 0} := by
      have : {s : ℤ → F | s k ≠ 0} = (fun s : ℤ → F ↦ s k) ⁻¹' {b : F | b ≠ 0} := rfl
      rw [this]
      exact measurable_pi_apply k MeasurableSet.of_discrete
    have h2 : MeasurableSet {s : ℤ → F | ∀ j : ℤ, k < j → s j = 0} := by
      have : {s : ℤ → F | ∀ j : ℤ, k < j → s j = 0} =
          ⋂ (j : {j : ℤ // k < j}), {s : ℤ → F | s j.1 = 0} := by ext s; simp
      rw [this]
      exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton 0)
    exact h1.inter h2
  have hdefault : ∀ s : ℤ → F, s ∉ ⋃ k : ℤ, E k →
      ({k : ℤ | s k ≠ 0} = ∅ ∨ ¬BddAbove {k : ℤ | s k ≠ 0}) := by
    intro s hs
    by_contra hne
    push Not at hne
    obtain ⟨hne', hbdd⟩ := hne
    set k₀ := sSup {k : ℤ | s k ≠ 0}
    have hk₀_mem : k₀ ∈ {k : ℤ | s k ≠ 0} := Int.csSup_mem hne' hbdd
    have hk₀_gt : ∀ j : ℤ, k₀ < j → s j = 0 := by
      intro j hj
      by_contra hne0
      have hle : j ≤ k₀ := le_csSup hbdd hne0
      omega
    exact hs (Set.mem_iUnion.mpr ⟨k₀, hk₀_mem, hk₀_gt⟩)
  let A_empty : Set (ℤ → F) := ⋂ k : ℤ, {s | s k = 0}
  let A_unbdd : Set (ℤ → F) := ⋂ M : ℤ, ⋃ j : {j : ℤ // M < j}, {s | s j.1 ≠ 0}
  have hm_empty : MeasurableSet A_empty :=
    MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) (measurableSet_singleton 0)
  have hm_unbdd : MeasurableSet A_unbdd :=
    MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun j ↦ by
      have : {s : ℤ → F | s j.1 ≠ 0} = (fun s : ℤ → F ↦ s j.1) ⁻¹' {b : F | b ≠ 0} := rfl
      rw [this]
      exact measurable_pi_apply j.1 MeasurableSet.of_discrete
  have hpart :
      highestIndex ⁻¹' {i} =
        E i ∪
        (if sSup (∅ : Set ℤ) = i then A_empty else ∅) ∪
        (if (0 : ℤ) = i then A_unbdd else ∅) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hE : ∃ k : ℤ, s ∈ E k
    · obtain ⟨k, hk⟩ := hE
      have hhi : highestIndex s = k := highestIndex_eq_of_max hk.1 hk.2
      have hnot_empty : s ∉ A_empty := by
        intro h; exact hk.1 (Set.mem_iInter.mp h k)
      have hnot_unbdd : s ∉ A_unbdd := by
        intro h
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp h k)
        exact hj (hk.2 j.1 j.2)
      have hnot_if1 : s ∉ (if sSup (∅ : Set ℤ) = i then A_empty else ∅) := by
        split_ifs <;> simp [hnot_empty]
      have hnot_if2 : s ∉ (if (0 : ℤ) = i then A_unbdd else ∅) := by
        split_ifs <;> simp [hnot_unbdd]
      rw [hhi]
      simp only [hnot_if1, hnot_if2, or_false]
      constructor
      · rintro rfl; exact hk
      · intro hsi
        have := highestIndex_eq_of_max hsi.1 hsi.2
        exact hhi.symm.trans this
    · have hnotEi : s ∉ E i := fun h ↦ hE ⟨i, h⟩
      rcases hdefault s (by simpa [Set.mem_iUnion] using hE) with hempty | hunbdd
      · have hs_empty : s ∈ A_empty := by
          rw [Set.mem_iInter]; intro k; by_contra hne
          exact Set.eq_empty_iff_forall_notMem.mp hempty k hne
        have hs_not_unbdd : s ∉ A_unbdd := by
          intro h
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp h 0)
          exact Set.eq_empty_iff_forall_notMem.mp hempty j.1 hj
        have hnot_if2 : s ∉ (if (0 : ℤ) = i then A_unbdd else ∅) := by
          split_ifs <;> simp [hs_not_unbdd]
        simp only [highestIndex, hempty, hnotEi, false_or, hnot_if2, or_false]
        split_ifs with hsi
        · simp [hsi, hs_empty]
        · simpa [Set.mem_empty_iff_false] using hsi
      · have hs_unbdd : s ∈ A_unbdd := by
          rw [Set.mem_iInter]; intro M
          rw [bddAbove_def] at hunbdd
          push Not at hunbdd
          obtain ⟨j, hj, hMj⟩ := hunbdd M
          exact Set.mem_iUnion.mpr ⟨⟨j, hMj⟩, hj⟩
        have hs_not_empty : s ∉ A_empty := by
          intro h; apply hunbdd; use 0; intro k hk
          exact absurd (Set.mem_iInter.mp h k) hk
        have hnot_if1 : s ∉ (if sSup (∅ : Set ℤ) = i then A_empty else ∅) := by
          split_ifs <;> simp [hs_not_empty]
        have hsup0 : sSup {k : ℤ | s k ≠ 0} = 0 := Int.csSup_of_not_bddAbove hunbdd
        simp only [highestIndex, hsup0, hnotEi, hnot_if1, false_or]
        split_ifs with h0i <;> simp [h0i, hs_unbdd]
  rw [hpart]
  refine ((hEm i).union ?_).union ?_
  · split_ifs <;> [exact hm_empty; exact MeasurableSet.empty]
  · split_ifs <;> [exact hm_unbdd; exact MeasurableSet.empty]

/-- Point-mass distribution of the highest index $B$ conditioned on a fixed offset $\theta$
(`eq:b=i`, `main.tex:518-528`): if $(S_j)_{j \in \mathbb{Z}}$ satisfies Theorem 1 with
$\|x\|_0 = k > 0$ and $m > 0$, then for every $i \in \mathbb{Z}$,
$$\mathbb{P}(B = i) = \nu(i + \theta - \log_2(k m^{-1}), 1 - |F|^{-1}).$$ -/
theorem highestIndex_prob_eq_nu {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Field F] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {S : ℤ → Ω → F} {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (θ : ℝ)
    (hS_meas : ∀ j, Measurable (S j))
    (hS_indep : iIndepFun S P)
    (hS_prob : ∀ j : ℤ, P.real {ω | S j ω ≠ 0} =
      (1 - Real.exp (-(k : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - θ))) *
        (1 - (Fintype.card F : ℝ)⁻¹)) (i : ℤ) :
    P {ω | highestIndex (fun j ↦ S j ω) = i} =
      ENNReal.ofReal (nu ((i : ℝ) + θ - Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹))
        (1 - (Fintype.card F : ℝ)⁻¹)) := by
  set c : ℝ := Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹)
  set r : ℝ := 1 - (Fintype.card F : ℝ)⁻¹
  have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ)⁻¹ := by positivity
  have h2c : (2 : ℝ) ^ c = (k : ℝ) * (m : ℝ)⁻¹ :=
    Real.rpow_logb (by norm_num) (by norm_num) hkm_pos
  have hcard_ge2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hr0 : 0 < r := by
    dsimp [r]
    have : (Fintype.card F : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hcard_ge2
    linarith
  have hr1 : r ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
    dsimp [r]; linarith
  have hprob_ne : ∀ j : ℤ, P {ω | S j ω ≠ 0} =
      ENNReal.ofReal ((1 - Real.exp (-(2 : ℝ) ^ (-((j : ℝ) + θ - c)))) * r) := by
    intro j
    have hpow : (2 : ℝ) ^ (-((j : ℝ) + θ - c)) =
        (k : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - θ) := by
      rw [show -((j : ℝ) + θ - c) = c + (-(j : ℝ) - θ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2c]
    have hreal : P.real {ω | S j ω ≠ 0} =
        (1 - Real.exp (-(2 : ℝ) ^ (-((j : ℝ) + θ - c)))) * r := by
      rw [hS_prob j, hpow]; ring_nf
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def, hreal]
  have hprob_eq : ∀ j : ℤ, P {ω | S j ω = 0} =
      ENNReal.ofReal (1 - (1 - Real.exp (-(2 : ℝ) ^ (-((j : ℝ) + θ - c)))) * r) := by
    intro j
    have hcompl : {ω | S j ω = 0} = ({ω | S j ω ≠ 0})ᶜ := by ext ω; simp
    have hm_ne : MeasurableSet {ω | S j ω ≠ 0} :=
      hS_meas j (t := {b : F | b ≠ 0}) MeasurableSet.of_discrete
    rw [hcompl, measure_compl hm_ne (measure_ne_top _ _), measure_univ, hprob_ne j]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (mul_nonneg
      (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le hr0.le)]
  let E : ℤ → Set Ω := fun k₀ ↦ {ω | S k₀ ω ≠ 0 ∧ ∀ j : ℤ, k₀ < j → S j ω = 0}
  have hE_meas : ∀ k₀ : ℤ, MeasurableSet (E k₀) := by
    intro k₀
    have h1 : MeasurableSet {ω | S k₀ ω ≠ 0} :=
      hS_meas k₀ (t := {b : F | b ≠ 0}) MeasurableSet.of_discrete
    have h2 : MeasurableSet {ω | ∀ j : ℤ, k₀ < j → S j ω = 0} := by
      have : {ω | ∀ j : ℤ, k₀ < j → S j ω = 0} =
          ⋂ j : {j : ℤ // k₀ < j}, {ω | S j.1 ω = 0} := by ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun j ↦ hS_meas j.1 (measurableSet_singleton 0)
    exact h1.inter h2
  have hE_prob : ∀ k₀ : ℤ,
      P (E k₀) = ENNReal.ofReal (nu ((k₀ : ℝ) + θ - c) r) := by
    intro k₀
    have hmap := hS_indep.map_fun_eq_infinitePi_map hS_meas
    let A : Set ℤ := Set.Ici k₀
    let t : ℤ → Set F := fun j ↦ if j = k₀ then {b : F | b ≠ 0} else {0}
    have hcyl : E k₀ = (fun ω j ↦ S j ω) ⁻¹' Set.pi A t := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, A, Set.mem_Ici, t]
      constructor
      · rintro ⟨hk0, hgt⟩ j hj
        split_ifs with heq
        · subst heq; exact hk0
        · exact hgt j (lt_of_le_of_ne hj (Ne.symm heq))
      · intro h
        refine ⟨by simpa using h k₀ le_rfl, fun j hj ↦ ?_⟩
        have hne : j ≠ k₀ := ne_of_gt hj
        simpa [hne] using h j hj.le
    have hm_pi : MeasurableSet (Set.pi A t) :=
      MeasurableSet.pi (Set.to_countable A) (fun _ _ ↦ MeasurableSet.of_discrete)
    rw [hcyl, ← Measure.map_apply (Measurable.of_eval hS_meas) hm_pi, hmap,
      Measure.infinitePi_pi_of_countable (fun j : ℤ ↦ P.map (S j))
        (s := A) (hs := inferInstance) (t := t) (fun _ _ ↦ MeasurableSet.of_discrete)]
    let e : ℕ ≃ A :=
      { toFun := fun n ↦ ⟨k₀ + (n : ℤ), Set.mem_Ici.mpr (by omega)⟩
        invFun := fun j ↦ (j.1 - k₀).toNat
        left_inv := fun n ↦ by simp
        right_inv := fun j ↦ Subtype.ext (by dsimp only; have := Set.mem_Ici.mp j.2; omega) }
    rw [← Equiv.tprod_eq e]
    have hfactor : ∀ n : ℕ,
        P.map (S (k₀ + (n : ℤ))) (t (k₀ + (n : ℤ))) =
          ENNReal.ofReal (if n = 0 then (1 - Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c)))) * r
            else 1 - (1 - Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c) - (n : ℝ)))) * r) := by
      intro n
      rw [Measure.map_apply (hS_meas _) MeasurableSet.of_discrete]
      cases n with
      | zero =>
        simp only [Nat.cast_zero, add_zero, t, ↓reduceIte]
        exact hprob_ne k₀
      | succ n =>
        have hne : k₀ + ((n + 1 : ℕ) : ℤ) ≠ k₀ := by omega
        simp only [t, hne, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hpre : S (k₀ + ((n + 1 : ℕ) : ℤ)) ⁻¹' {0} =
            {ω | S (k₀ + ((n + 1 : ℕ) : ℤ)) ω = 0} := rfl
        rw [hpre, hprob_eq]
        have hexp : -((((k₀ + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + θ - c)) =
            -((k₀ : ℝ) + θ - c) - ((n + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp]
    simp_rw [show ∀ n : ℕ, (e n : ℤ) = k₀ + (n : ℤ) from fun _ ↦ rfl]
    simp_rw [hfactor]
    let g : ℕ → ℝ := fun n ↦
      if n = 0 then (1 - Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c)))) * r
      else 1 - (1 - Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c) - (n : ℝ)))) * r
    have hg_nn : ∀ n : ℕ, 0 ≤ g n := by
      intro n
      cases n with
      | zero =>
        dsimp [g]
        exact mul_nonneg (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le hr0.le
      | succ n =>
        dsimp [g]
        have h1 : 0 < 1 - Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c) - ((n + 1 : ℕ) : ℝ))) :=
          one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)
        have h2 : (1 - Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c) - ((n + 1 : ℕ) : ℝ)))) * r ≤
            1 - Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c) - ((n + 1 : ℕ) : ℝ))) :=
          mul_le_of_le_one_right h1.le hr1
        have hexp : 0 < Real.exp (-(2 : ℝ) ^ (-((k₀ : ℝ) + θ - c) - ((n + 1 : ℕ) : ℝ))) :=
          Real.exp_pos _
        linarith
    have hg_hasProd : HasProd g (nu ((k₀ : ℝ) + θ - c) r) := hasProd_nu_nat hr1
    have hENN_hasProd : HasProd (fun n : ℕ ↦ ENNReal.ofReal (g n))
        (ENNReal.ofReal (nu ((k₀ : ℝ) + θ - c) r)) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto (nu ((k₀ : ℝ) + θ - c) r)).comp hg_hasProd
      refine h1.congr fun s ↦ ?_
      simp only [Function.comp_apply]
      exact ENNReal.ofReal_prod_of_nonneg (fun n _ ↦ hg_nn n)
    exact hENN_hasProd.tprod_eq
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.1 (h1.2 k₂ hlt)
    · exact h1.1 (h2.2 k₁ hgt)
  have hunion_one : P (⋃ k₀ : ℤ, E k₀) = 1 := by
    rw [measure_iUnion hE_disj hE_meas]
    simp_rw [hE_prob]
    have hhs := hasSum_nu_int_shift hr0 hr1 (θ - c)
    have hrew : (fun k₀ : ℤ ↦ ENNReal.ofReal (nu ((k₀ : ℝ) + θ - c) r)) =
        fun k₀ : ℤ ↦ ENNReal.ofReal (nu ((k₀ : ℝ) + (θ - c)) r) := by
      ext k₀; ring_nf
    rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ nu_nonneg hr0.le hr1) hhs.summable,
      hhs.tsum_eq, ENNReal.ofReal_one]
  have hsub : E i ⊆ {ω | highestIndex (fun j ↦ S j ω) = i} :=
    fun ω hω ↦ highestIndex_eq_of_max hω.1 hω.2
  have hdiff_sub : {ω | highestIndex (fun j ↦ S j ω) = i} \ E i ⊆ (⋃ k₀ : ℤ, E k₀)ᶜ := by
    intro ω ⟨hhi, hnotEi⟩ hun
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hun
    have heq : k₀ = i := (highestIndex_eq_of_max hk₀.1 hk₀.2).symm.trans hhi
    exact hnotEi (heq ▸ hk₀)
  have hcompl_zero : P (⋃ k₀ : ℤ, E k₀)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion hE_meas) (measure_ne_top _ _), measure_univ,
      hunion_one, tsub_self]
  have hdiff_zero : P ({ω | highestIndex (fun j ↦ S j ω) = i} \ E i) = 0 :=
    measure_mono_null hdiff_sub hcompl_zero
  have heq_set : {ω | highestIndex (fun j ↦ S j ω) = i} =
      E i ∪ ({ω | highestIndex (fun j ↦ S j ω) = i} \ E i) := (Set.union_sdiff_cancel hsub).symm
  have hP_eq : P {ω | highestIndex (fun j ↦ S j ω) = i} = P (E i) := by
    apply le_antisymm
    · calc
        P {ω | highestIndex (fun j ↦ S j ω) = i}
            = P (E i ∪ ({ω | highestIndex (fun j ↦ S j ω) = i} \ E i)) := congrArg P heq_set
        _ ≤ P (E i) + P ({ω | highestIndex (fun j ↦ S j ω) = i} \ E i) := measure_union_le _ _
        _ = P (E i) := by rw [hdiff_zero, add_zero]
    · exact measure_mono hsub
  rw [hP_eq, hE_prob i]

/-- Shifted limiting density measure `volume.withDensity (fun z ↦ ENNReal.ofReal (nu (z - c) r))`.
-/
noncomputable def shiftedNuMeasure (c r : ℝ) : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (nu (z - c) r))

theorem shiftedNuMeasure_eq_map_add (c r : ℝ) :
    shiftedNuMeasure c r = (nuMeasure r).map (· + c) := by
  ext A hA
  unfold shiftedNuMeasure
  rw [Measure.map_apply (measurable_add_const c) hA,
    withDensity_apply _ hA, nuMeasure_apply r ((measurable_add_const c) hA)]
  have hmp : MeasurePreserving (· + c) volume volume := measurePreserving_add_right volume c
  have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c)
    (fun z ↦ ENNReal.ofReal (nu (z - c) r)) A
  simpa [add_sub_cancel_right] using h1.symm

/-- **Lemma 2 (p.d.f. of $W$)** (`lem:density`, `eq:density`, `main.tex:511-539`):
For any Markov kernel `κ : Kernel ℝ Ω` such that for each offset $\theta \in [0, 1)$, the random
memory vector $S$ satisfies Theorem 1 (`thm:char_typcsa_state`) with $\|x\|_0 = k > 0$ and
$m > 0$, under the joint measure `P = offsetMeasure ⊗ₘ κ`, the highest position
$W(\theta, \omega) = B(\omega) + \theta$ has law `shiftedNuMeasure (log₂ (k / m)) (1 - |F|⁻¹)`
and probability density function
$f_W(z) = \nu(z - \log_2(k m^{-1}), 1 - |F|^{-1})$. -/
theorem lem_density {Ω F : Type*} [MeasurableSpace Ω]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (κ : Kernel ℝ Ω) [IsMarkovKernel κ]
    (S : ℤ → Ω → F) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hS_meas : ∀ j, Measurable (S j))
    (hS_indep : ∀ θ ∈ Set.Ico (0 : ℝ) 1, iIndepFun S (κ θ))
    (hS_prob : ∀ θ ∈ Set.Ico (0 : ℝ) 1, ∀ j : ℤ, (κ θ).real {ω | S j ω ≠ 0} =
      (1 - Real.exp (-(k : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - θ))) *
        (1 - (Fintype.card F : ℝ)⁻¹)) :
    let P := offsetMeasure ⊗ₘ κ
    let W : ℝ × Ω → ℝ := highestPosition (fun p ↦ highestIndex (fun j ↦ S j p.2)) Prod.fst
    P.map W = shiftedNuMeasure (Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹))
        (1 - (Fintype.card F : ℝ)⁻¹) ∧
    HasPDF W P volume ∧
    pdf W P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (nu (z - Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹))
        (1 - (Fintype.card F : ℝ)⁻¹)) := by
  classical
  intro P W
  set c : ℝ := Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹)
  set r : ℝ := 1 - (Fintype.card F : ℝ)⁻¹
  have hr1 : r ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
    dsimp [r]; linarith
  have hB_meas : Measurable (fun ω ↦ highestIndex (fun j ↦ S j ω)) :=
    measurable_highestIndex.comp (Measurable.of_eval hS_meas)
  have hW_meas : Measurable W :=
    ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (hB_meas.comp measurable_snd)).add measurable_fst
  have hmap : P.map W = shiftedNuMeasure c r := by
    ext A hA
    rw [Measure.map_apply hW_meas hA, Measure.compProd_apply (hW_meas hA), lintegral_offsetMeasure]
    unfold shiftedNuMeasure
    rw [withDensity_apply _ hA]
    have hslice : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
        κ θ (Prod.mk θ ⁻¹' (W ⁻¹' A)) =
          ∑' i : ℤ, A.indicator (fun z ↦ ENNReal.ofReal (nu (z - c) r)) ((i : ℝ) + θ) := by
      intro θ hθ
      have hdecomp : Prod.mk θ ⁻¹' (W ⁻¹' A) =
          ⋃ i : ℤ, if ((i : ℝ) + θ ∈ A) then {ω | highestIndex (fun j ↦ S j ω) = i} else ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, W, highestPosition]
        constructor
        · intro hmem
          refine ⟨highestIndex (fun j ↦ S j ω), ?_⟩
          simp [hmem]
        · rintro ⟨i, hi⟩
          split_ifs at hi with hmem
          · rw [hi]; exact hmem
          · exact False.elim hi
      have hdisj : Pairwise (Function.onFun Disjoint fun i : ℤ ↦
          if ((i : ℝ) + θ ∈ A) then {ω | highestIndex (fun j ↦ S j ω) = i} else ∅) := by
        intro i₁ i₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        split_ifs at h1 h2 with hm1 hm2
        · exact hne (h1.symm.trans h2)
        all_goals exact False.elim (by assumption)
      have hm_i : ∀ i : ℤ, MeasurableSet
          (if ((i : ℝ) + θ ∈ A) then {ω | highestIndex (fun j ↦ S j ω) = i} else ∅) := by
        intro i
        split_ifs
        · exact hB_meas (measurableSet_singleton i)
        · exact MeasurableSet.empty
      rw [hdecomp, measure_iUnion hdisj hm_i]
      congr 1; ext i
      split_ifs with hmem
      · rw [Set.indicator_of_mem hmem]
        exact highestIndex_prob_eq_nu hk hm θ hS_meas (hS_indep θ hθ) (hS_prob θ hθ) i
      · rw [Set.indicator_of_notMem hmem, measure_empty]
    calc
      ∫⁻ θ in Set.Ico (0 : ℝ) 1, κ θ (Prod.mk θ ⁻¹' (W ⁻¹' A))
          = ∫⁻ θ in Set.Ico (0 : ℝ) 1,
              ∑' i : ℤ, A.indicator (fun z ↦ ENNReal.ofReal (nu (z - c) r)) ((i : ℝ) + θ) :=
        setLIntegral_congr_fun measurableSet_Ico hslice
      _ = ∫⁻ z, A.indicator (fun z ↦ ENNReal.ofReal (nu (z - c) r)) z := by
        have hm_ind : Measurable (A.indicator fun z ↦ ENNReal.ofReal (nu (z - c) r)) :=
          (ENNReal.measurable_ofReal.comp ((measurable_nu hr1).comp
            (measurable_id.sub measurable_const))).indicator hA
        exact (lintegral_eq_lintegral_Ico_tsum_int hm_ind).symm
      _ = ∫⁻ z in A, ENNReal.ofReal (nu (z - c) r) := lintegral_indicator hA _
  have hm_dens : Measurable (fun z ↦ ENNReal.ofReal (nu (z - c) r)) :=
    ENNReal.measurable_ofReal.comp ((measurable_nu hr1).comp (measurable_id.sub measurable_const))
  have hpdf : HasPDF W P volume :=
    hasPDF_of_map_eq_withDensity hW_meas.aemeasurable _ hm_dens.aemeasurable hmap
  have hpdf_eq : pdf W P volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (nu (z - c) r) :=
    (pdf.eq_of_map_eq_withDensity _ hm_dens.aemeasurable).mp hmap
  exact ⟨hmap, hpdf, hpdf_eq⟩

/-- Specialization of Lemma 2 to the concrete Poissonized subsketch measure `subsketchMeasure`. -/
theorem lem_density_concrete {U F : Type*} [Fintype U]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m : ℕ} (hm : 0 < m) {x : U → F} (hx : 0 < hammingNorm x) :
    let P := subsketchMeasure U F m
    let W : ℝ × (U × ℤ → Bool × F) → ℝ :=
      highestPosition
        (fun p ↦ highestIndex (fun j ↦ poissonSubsketchState x
          (fun v l ↦ (p.2 (v, l)).1) (fun v l ↦ (p.2 (v, l)).2) j))
        Prod.fst
    P.map W = shiftedNuMeasure (Real.logb 2 ((hammingNorm x : ℝ) * (m : ℝ)⁻¹))
      (1 - (Fintype.card F : ℝ)⁻¹) := by
  intro P W
  let S : ℤ → (U × ℤ → Bool × F) → F :=
    fun j ω ↦ poissonSubsketchState x (fun v l ↦ (ω (v, l)).1) (fun v l ↦ (ω (v, l)).2) j
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ measurable_poissonSubsketchState_coord x j
  have hthm : ∀ θ : ℝ,
      iIndepFun S (hashTableKernel U F m θ) ∧
      ∀ j : ℤ, (hashTableKernel U F m θ).real {ω | S j ω ≠ 0} =
        (1 - Real.exp (-(hammingNorm x : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - θ))) *
          (1 - (Fintype.card F : ℝ)⁻¹) := by
    intro θ
    rw [hashTableKernel_apply]
    obtain ⟨hHm, hGm, hHi, hGi, hHGi, hHz, hGu⟩ :=
      hashTableMeasure_satisfies_assumptions U F m θ
    exact thm_char_typcsa_state (m := m) x θ hHm hGm hHi hGi hHGi hHz hGu
  rw [map_subsketchMeasure]
  exact (lem_density (hashTableKernel U F m) S hx hm hS_meas
    (fun θ _ ↦ (hthm θ).1) (fun θ _ ↦ (hthm θ).2)).1

end HighestIndexAndDensity

/-! ### Lemma 3 (`lem:mgf`) and Theorem 2 (`thm:fpcsa`) -/

section EstimatorAnalysis

/-- **Lemma 3 (base-2 moment generating function of $W$)** (`lem:mgf`, `main.tex:548-564`):
For $t \in (0, 1)$, a finite field $F$, $m > 0$, $k = \|x\|_0 > 0$, and any random variable $W$
having density $\nu(z - \log_2(k m^{-1}), 1 - |F|^{-1})$,
$$\mathbb{E}[2^{t W}] = k^t m^{-t} \phi(t, 1 - |F|^{-1}).$$ -/
theorem lem_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Type*) [Field F] [Fintype F]
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hmap : P.map W = shiftedNuMeasure (Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹))
      (1 - (Fintype.card F : ℝ)⁻¹))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Integrable (fun ω ↦ (2 : ℝ) ^ (t * W ω)) P ∧
    ∫ ω, (2 : ℝ) ^ (t * W ω) ∂P =
      (k : ℝ) ^ t * (m : ℝ) ^ (-t) * phi t (1 - (Fintype.card F : ℝ)⁻¹) := by
  set c : ℝ := Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹)
  set r : ℝ := 1 - (Fintype.card F : ℝ)⁻¹
  have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ)⁻¹ := by positivity
  have h2c : (2 : ℝ) ^ c = (k : ℝ) * (m : ℝ)⁻¹ :=
    Real.rpow_logb (by norm_num) (by norm_num) hkm_pos
  have hcard_ge2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hr0 : 0 < r := by
    dsimp [r]
    have : (Fintype.card F : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hcard_ge2
    linarith
  have hr1 : r ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
    dsimp [r]; linarith
  have hmap_shift : P.map (fun ω ↦ W ω - c) = nuMeasure r := by
    have h1 : P.map (fun ω ↦ W ω - c) = (P.map W).map (· - c) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_sub_const c).aemeasurable hW).symm
    rw [h1, hmap, shiftedNuMeasure_eq_map_add c r,
      Measure.map_map (measurable_sub_const c) (measurable_add_const c)]
    have hid : ((· - c) ∘ (· + c)) = (id : ℝ → ℝ) := by ext z; simp
    rw [hid, Measure.map_id]
  have hfactor : ∀ ω, (2 : ℝ) ^ (t * W ω) =
      ((k : ℝ) ^ t * (m : ℝ) ^ (-t)) * (2 : ℝ) ^ (t * (W ω - c)) := by
    intro ω
    have h2tc : (2 : ℝ) ^ (t * c) = (k : ℝ) ^ t * (m : ℝ) ^ (-t) := by
      rw [mul_comm t c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2c,
        Real.mul_rpow (Nat.cast_nonneg k) (by positivity),
        Real.inv_rpow (Nat.cast_nonneg m), Real.rpow_neg (Nat.cast_nonneg m)]
    rw [← h2tc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hWsub_meas : AEMeasurable (fun ω ↦ W ω - c) P := hW.sub aemeasurable_const
  have hg_meas : Measurable (fun z : ℝ ↦ (2 : ℝ) ^ (t * z)) := by fun_prop
  have hint_sub : Integrable (fun ω ↦ (2 : ℝ) ^ (t * (W ω - c))) P :=
    (integrable_comp_iff_of_map_eq_nuMeasure hWsub_meas hr0.le hr1 hmap_shift hg_meas).mpr
      (integrable_rpow_mul_nu ht0 ht1 hr0 hr1)
  refine ⟨?_, ?_⟩
  · simp_rw [hfactor]
    exact hint_sub.const_mul _
  · simp_rw [hfactor]
    rw [integral_const_mul, phi_eq_integral_rpow hWsub_meas hr0.le hr1 hmap_shift]

/-- The $F$-PCSA estimator (`thm:fpcsa`, `main.tex:569-571`):
$$\widehat{\|x\|_0} = \phi(1/m, 1 - |F|^{-1})^{-m} \cdot m \cdot 2^{\frac{1}{m} \sum_{i=1}^m W_i}.$$
-/
noncomputable def fpcsaEstimator {Ω : Type*} (F : Type*) [Fintype F]
    (m : ℕ) (W : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  phi (1 / (m : ℝ)) (1 - (Fintype.card F : ℝ)⁻¹) ^ (-(m : ℤ)) * (m : ℝ) *
    (2 : ℝ) ^ (((m : ℝ)⁻¹) * ∑ i : Fin m, W i ω)

/-- **Theorem 2 ($F$-PCSA)** (`thm:fpcsa`, `eq:rough_bound`, `main.tex:567-615`):
Let $F$ be a finite field, $m \ge 3$ the number of i.i.d. subsketches, $k = \|x\|_0 > 0$, and
$W_1, \dots, W_m$ their mutually independent highest positions with density
$\nu(z - \log_2(k m^{-1}), 1 - |F|^{-1})$. Writing $r = 1 - |F|^{-1}$ and
$\widehat{k} = \mathrm{fpcsaEstimator}\, F\, m\, W$:
1. $\widehat{k}$ is unbiased: $\mathbb{E}[\widehat{k}] = k$.
2. Exact variance:
   $\mathbb{V}[\widehat{k}] = (\phi(1/m, r)^{-2m} \phi(2/m, r)^m - 1) k^2$.
3. Asymptotic normalization factor as $M \to \infty$:
   $\phi(1/M, r)^{-M} = 2^{-\psi_{\mathbb{E}}(|F|)} + O(M^{-1})$.
4. Asymptotic variance factor as $M \to \infty$:
   $\phi(1/M, r)^{-2M} \phi(2/M, r)^M - 1 = (\log 2)^2 M^{-1} \psi_{\mathbb{V}}(|F|) + O(M^{-2})$.
5. Rough relative error bound (`eq:rough_bound`):
   $\sqrt{(\log 2)^2 \psi_{\mathbb{V}}(|F|)} < \sqrt{79}$. -/
theorem thm_fpcsa {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Type*) [Field F] [Fintype F]
    {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m)
    {W : Fin m → Ω → ℝ}
    (hW_meas : ∀ i, AEMeasurable (W i) P)
    (hW_indep : iIndepFun W P)
    (hW_law : ∀ i, P.map (W i) = shiftedNuMeasure (Real.logb 2 ((k : ℝ) * (m : ℝ)⁻¹))
      (1 - (Fintype.card F : ℝ)⁻¹)) :
    let r : ℝ := 1 - (Fintype.card F : ℝ)⁻¹
    (∫ ω, fpcsaEstimator F m W ω ∂P = (k : ℝ)) ∧
    (variance (fpcsaEstimator F m W) P =
      (phi (1 / (m : ℝ)) r ^ (-(2 * m : ℤ)) * phi (2 / (m : ℝ)) r ^ m - 1) * (k : ℝ) ^ 2) ∧
    ((fun M : ℕ ↦ phi (1 / (M : ℝ)) r ^ (-(M : ℤ)) - (2 : ℝ) ^ (-psiExpectation (Fintype.card F)))
      =O[atTop] (fun M : ℕ ↦ ((M : ℝ))⁻¹)) ∧
    ((fun M : ℕ ↦ (phi (1 / (M : ℝ)) r ^ (-(2 * M : ℤ)) * phi (2 / (M : ℝ)) r ^ M - 1) -
      (Real.log 2) ^ 2 * (M : ℝ)⁻¹ * psiVariance (Fintype.card F)) =O[atTop]
      (fun M : ℕ ↦ ((M : ℝ) ^ 2)⁻¹)) ∧
    (Real.sqrt ((Real.log 2) ^ 2 * psiVariance (Fintype.card F)) < Real.sqrt 79) := by
  intro r
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hcard_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card (α := F)
  have hr0 : (1 / 2 : ℝ) ≤ r := by
    dsimp [r]
    have h2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard_ge2
    have : (Fintype.card F : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  have hr1 : r ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
    dsimp [r]; linarith
  have ht1_0 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have ht1_1 : 1 / (m : ℝ) < 1 := by rw [div_lt_one hm_real]; exact_mod_cast (by omega : 1 < m)
  have ht2_0 : (0 : ℝ) < 2 / (m : ℝ) := by positivity
  have ht2_1 : 2 / (m : ℝ) < 1 := by rw [div_lt_one hm_real]; exact_mod_cast (by omega : 2 < m)
  have hphi1_pos : 0 < phi (1 / (m : ℝ)) r := phi_pos ht1_0 ht1_1 (by linarith) hr1
  have hprod_exp : ∀ (c : ℝ) (ω : Ω),
      (2 : ℝ) ^ (c * ∑ i : Fin m, W i ω) = ∏ i : Fin m, (2 : ℝ) ^ (c * W i ω) := by
    intro c ω
    rw [Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hprod_int : ∀ {t : ℝ}, 0 < t → t < 1 →
      Integrable (fun ω ↦ ∏ i : Fin m, (2 : ℝ) ^ (t * W i ω)) P ∧
      ∫ ω, (∏ i : Fin m, (2 : ℝ) ^ (t * W i ω)) ∂P =
        ((k : ℝ) ^ t * (m : ℝ) ^ (-t) * phi t r) ^ m := by
    intro t ht0 ht1
    have hmgf_i : ∀ i : Fin m,
        Integrable (fun ω ↦ (2 : ℝ) ^ (t * W i ω)) P ∧
        ∫ ω, (2 : ℝ) ^ (t * W i ω) ∂P = (k : ℝ) ^ t * (m : ℝ) ^ (-t) * phi t r :=
      fun i ↦ lem_mgf F hk hm_pos (hW_meas i) (hW_law i) ht0 ht1
    have hf_meas : ∀ _i : Fin m, Measurable (fun z : ℝ ↦ (2 : ℝ) ^ (t * z)) :=
      fun _ ↦ by fun_prop
    have hind_exp : iIndepFun (fun i : Fin m ↦ fun ω ↦ (2 : ℝ) ^ (t * W i ω)) P :=
      hW_indep.comp (fun _ z ↦ (2 : ℝ) ^ (t * z)) hf_meas
    have hint_prod : Integrable (fun ω ↦ ∏ i : Fin m, (2 : ℝ) ^ (t * W i ω)) P := by
      have hsub : ∀ s : Finset (Fin m),
          Integrable (fun ω ↦ ∏ i ∈ s, (2 : ℝ) ^ (t * W i ω)) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a u hau ih =>
          have hrew : (fun ω ↦ ∏ i ∈ insert a u, (2 : ℝ) ^ (t * W i ω)) =
              (fun ω ↦ (2 : ℝ) ^ (t * W a ω)) * (fun ω ↦ ∏ i ∈ u, (2 : ℝ) ^ (t * W i ω)) := by
            ext ω; simp [Finset.prod_insert hau]
          rw [hrew]
          have hind_au : IndepFun (fun ω ↦ (2 : ℝ) ^ (t * W a ω))
              (fun ω ↦ ∏ i ∈ u, (2 : ℝ) ^ (t * W i ω)) P := by
            have h1 := hind_exp.indepFun_finsetProd_of_notMem₀
              (fun i ↦ (hf_meas i).comp_aemeasurable (hW_meas i)) hau
            exact h1.symm.congr (Eventually.of_forall fun _ ↦ rfl)
              (Eventually.of_forall fun ω ↦ by simp [Finset.prod_apply])
          exact hind_au.integrable_mul (hmgf_i a).1 ih
      exact hsub Finset.univ
    have hval : ∫ ω, (∏ i : Fin m, (2 : ℝ) ^ (t * W i ω)) ∂P =
        ((k : ℝ) ^ t * (m : ℝ) ^ (-t) * phi t r) ^ m := by
      have h1 := hW_indep.integral_fun_prod_comp hW_meas
        (f := fun _ z ↦ (2 : ℝ) ^ (t * z)) (fun i ↦ (hf_meas i).aestronglyMeasurable)
      rw [h1]
      simp_rw [fun i ↦ (hmgf_i i).2]
      simp
    exact ⟨hint_prod, hval⟩
  -- 1. Unbiasedness
  set c_est : ℝ := phi (1 / (m : ℝ)) r ^ (-(m : ℤ)) * (m : ℝ)
  have hest_eq : ∀ ω, fpcsaEstimator F m W ω =
      c_est * ∏ i : Fin m, (2 : ℝ) ^ ((1 / (m : ℝ)) * W i ω) := by
    intro ω
    unfold fpcsaEstimator
    rw [hprod_exp, ← one_div (m : ℝ)]
  have h1_prod := hprod_int ht1_0 ht1_1
  have hunbiased : ∫ ω, fpcsaEstimator F m W ω ∂P = (k : ℝ) := by
    simp_rw [hest_eq]
    rw [integral_const_mul, h1_prod.2]
    dsimp [c_est]
    have hk_pow : ((k : ℝ) ^ (1 / (m : ℝ))) ^ m = (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
      have : 1 / (m : ℝ) * (m : ℝ) = 1 := by field_simp [hm_real.ne']
      rw [this, Real.rpow_one]
    have hm_pow : ((m : ℝ) ^ (-(1 / (m : ℝ)))) ^ m = (m : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
      have : -(1 / (m : ℝ)) * (m : ℝ) = -1 := by field_simp [hm_real.ne']
      rw [this, Real.rpow_neg_one]
    rw [mul_pow, mul_pow, hk_pow, hm_pow, zpow_neg, zpow_natCast]
    have hphi_pow : phi (1 / (m : ℝ)) r ^ m ≠ 0 := (pow_pos hphi1_pos m).ne'
    field_simp [hm_real.ne', hphi_pow]
  -- 2. Exact variance
  have h2_prod := hprod_int ht2_0 ht2_1
  have hest_sq : ∀ ω, fpcsaEstimator F m W ω ^ 2 =
      c_est ^ 2 * ∏ i : Fin m, (2 : ℝ) ^ ((2 / (m : ℝ)) * W i ω) := by
    intro ω
    rw [hest_eq ω, mul_pow, ← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hmemLp : MemLp (fpcsaEstimator F m W) 2 P := by
    have hm_est : AEStronglyMeasurable (fpcsaEstimator F m W) P := by
      have hrew : fpcsaEstimator F m W =
          fun ω ↦ c_est * ∏ i : Fin m, (2 : ℝ) ^ ((1 / (m : ℝ)) * W i ω) := funext hest_eq
      rw [hrew]
      exact (h1_prod.1.const_mul c_est).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm_est]
    simp_rw [hest_sq]
    exact h2_prod.1.const_mul _
  have hvar : variance (fpcsaEstimator F m W) P =
      (phi (1 / (m : ℝ)) r ^ (-(2 * m : ℤ)) * phi (2 / (m : ℝ)) r ^ m - 1) * (k : ℝ) ^ 2 := by
    rw [variance_eq_sub hmemLp, hunbiased]
    have hE2 : ∫ ω, fpcsaEstimator F m W ω ^ 2 ∂P =
        phi (1 / (m : ℝ)) r ^ (-(2 * m : ℤ)) * phi (2 / (m : ℝ)) r ^ m * (k : ℝ) ^ 2 := by
      simp_rw [hest_sq]
      rw [integral_const_mul, h2_prod.2]
      dsimp [c_est]
      have hk_pow : ((k : ℝ) ^ (2 / (m : ℝ))) ^ m = (k : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
        have : 2 / (m : ℝ) * (m : ℝ) = 2 := by field_simp [hm_real.ne']
        rw [this, Real.rpow_two]
      have hm_pow : ((m : ℝ) ^ (-(2 / (m : ℝ)))) ^ m = ((m : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
        have : -(2 / (m : ℝ)) * (m : ℝ) = -2 := by field_simp [hm_real.ne']
        rw [this, Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_two]
      have hzpow : (phi (1 / (m : ℝ)) r ^ (-(m : ℤ))) ^ 2 =
          phi (1 / (m : ℝ)) r ^ (-(2 * m : ℤ)) := by
        rw [← zpow_natCast (phi (1 / (m : ℝ)) r ^ (-(m : ℤ))) 2, ← zpow_mul]
        congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, hk_pow, hm_pow, hzpow]
      have hm2_ne : (m : ℝ) ^ 2 ≠ 0 := (pow_pos hm_real 2).ne'
      field_simp [hm2_ne]
    change (∫ ω, fpcsaEstimator F m W ω ^ 2 ∂P) - (k : ℝ) ^ 2 = _
    rw [hE2]
    ring
  -- 3, 4 & 5. Asymptotics and rough bound via Theorem 6 (`thm_psi_asym`).
  have hprob_nu : IsProbabilityMeasure (nuMeasure r) :=
    isProbabilityMeasure_nuMeasure (by linarith) hr1
  have hasym := thm_psi_asym (P := nuMeasure r) (X := id) aemeasurable_id hr0 hr1 Measure.map_id
  have hpsiE : ∫ ω, (id : ℝ → ℝ) ω ∂nuMeasure r = psiExpectation (Fintype.card F) :=
    (psiExpectation_eq_integral aemeasurable_id hcard_ge2 Measure.map_id).symm
  have hpsiV : variance (id : ℝ → ℝ) (nuMeasure r) = psiVariance (Fintype.card F) :=
    (psiVariance_eq_variance aemeasurable_id Measure.map_id).symm
  have hasym1 :
      (fun M : ℕ ↦ phi (1 / (M : ℝ)) r ^ (-(M : ℤ)) -
        (2 : ℝ) ^ (-psiExpectation (Fintype.card F))) =O[atTop] (fun M : ℕ ↦ ((M : ℝ))⁻¹) := by
    rw [← hpsiE]; exact hasym.1
  have hasym2 :
      (fun M : ℕ ↦ (phi (1 / (M : ℝ)) r ^ (-(2 * M : ℤ)) * phi (2 / (M : ℝ)) r ^ M - 1) -
        (Real.log 2) ^ 2 * (M : ℝ)⁻¹ * psiVariance (Fintype.card F)) =O[atTop]
      (fun M : ℕ ↦ ((M : ℝ) ^ 2)⁻¹) := by
    refine hasym.2.1.congr' (Eventually.of_forall fun M ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    have hz : phi (1 / (M : ℝ)) r ^ (-(2 * M : ℤ)) * phi (2 / (M : ℝ)) r ^ M =
        phi (2 / (M : ℝ)) r ^ M / phi (1 / (M : ℝ)) r ^ (2 * M) := by
      rw [zpow_neg, ← Nat.cast_ofNat, ← Nat.cast_mul, zpow_natCast, inv_mul_eq_div]
    rw [hz, hpsiV]
    ring
  have hrough : Real.sqrt ((Real.log 2) ^ 2 * psiVariance (Fintype.card F)) < Real.sqrt 79 :=
    Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (hpsiV ▸ variance_nonneg _ _))
      (log_two_sq_mul_psiVariance_lt hcard_ge2)
  exact ⟨hunbiased, hvar, hasym1, hasym2, hrough⟩

/-- Chebyshev $(1 \pm \epsilon)$-approximation bound (`main.tex:618`):
for any unbiased estimator $\widehat{k}$ of $k > 0$ with finite variance,
$\mathbb{P}(|\widehat{k} - k| \ge \epsilon k) \le
\frac{\mathbb{V}[\widehat{k}]}{\epsilon^2 k^2}$. -/
theorem fpcsa_chebyshev_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {est : Ω → ℝ} {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hmem : MemLp est 2 P) (hunbiased : ∫ ω, est ω ∂P = k) :
    P.real {ω | ε * k ≤ |est ω - k|} ≤ variance est P / (ε * k) ^ 2 := by
  have h := meas_ge_le_variance_div_sq hmem (c := ε * k) (mul_pos hε hk)
  rw [hunbiased] at h
  rw [Measure.real]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg est P) (sq_nonneg _))] at h1

/-- Concrete joint non-vacuity and end-to-end realization of Theorem 2 (`thm_fpcsa`):
on the product probability space `Measure.pi (fun _ : Fin m ↦ subsketchMeasure U F m)` of $m \ge 3$
independent Poissonized $F$-PCSA subsketches, the highest positions $W_1, \dots, W_m$ satisfy all
hypotheses of `thm_fpcsa` simultaneously, so the estimator is unbiased with the exact variance
formula of Theorem 2. -/
theorem fpcsa_concrete_realization {U F : Type*} [Fintype U]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m : ℕ} (hm : 3 ≤ m) {x : U → F} (hx : 0 < hammingNorm x) :
    let P := Measure.pi (fun _ : Fin m ↦ subsketchMeasure U F m)
    let W : Fin m → (Fin m → ℝ × (U × ℤ → Bool × F)) → ℝ := fun i ω ↦
      highestPosition
        (fun p ↦ highestIndex (fun j ↦ poissonSubsketchState x
          (fun v l ↦ (p.2 (v, l)).1) (fun v l ↦ (p.2 (v, l)).2) j))
        Prod.fst (ω i)
    (∫ ω, fpcsaEstimator F m W ω ∂P = (hammingNorm x : ℝ)) ∧
    (variance (fpcsaEstimator F m W) P =
      (phi (1 / (m : ℝ)) (1 - (Fintype.card F : ℝ)⁻¹) ^ (-(2 * m : ℤ)) *
        phi (2 / (m : ℝ)) (1 - (Fintype.card F : ℝ)⁻¹) ^ m - 1) * (hammingNorm x : ℝ) ^ 2) := by
  intro P W
  let w0 : ℝ × (U × ℤ → Bool × F) → ℝ :=
    highestPosition
      (fun p ↦ highestIndex (fun j ↦ poissonSubsketchState x
        (fun v l ↦ (p.2 (v, l)).1) (fun v l ↦ (p.2 (v, l)).2) j))
      Prod.fst
  have hw0_meas : Measurable w0 := by
    have hS : ∀ j : ℤ, Measurable (fun ω : U × ℤ → Bool × F ↦ poissonSubsketchState x
        (fun v l ↦ (ω (v, l)).1) (fun v l ↦ (ω (v, l)).2) j) :=
      fun j ↦ measurable_poissonSubsketchState_coord x j
    exact ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      ((measurable_highestIndex.comp (Measurable.of_eval hS)).comp measurable_snd)).add
      measurable_fst
  have hW_meas : ∀ i : Fin m, AEMeasurable (W i) P :=
    fun i ↦ (hw0_meas.comp (measurable_pi_apply i)).aemeasurable
  have hW_indep : iIndepFun W P := by
    have hpi : P = Measure.infinitePi (fun _ : Fin m ↦ subsketchMeasure U F m) :=
      (Measure.infinitePi_eq_pi (μ := fun _ : Fin m ↦ subsketchMeasure U F m)).symm
    rw [hpi]
    exact iIndepFun_infinitePi (X := fun (_ : Fin m) ↦ w0) (fun _ ↦ hw0_meas)
  have hW_law : ∀ i : Fin m,
      P.map (W i) = shiftedNuMeasure (Real.logb 2 ((hammingNorm x : ℝ) * (m : ℝ)⁻¹))
        (1 - (Fintype.card F : ℝ)⁻¹) := by
    intro i
    have hpi : P.map (fun ω ↦ ω i) = subsketchMeasure U F m :=
      (measurePreserving_eval (fun _ : Fin m ↦ subsketchMeasure U F m) i).map_eq
    rw [show W i = w0 ∘ (fun ω ↦ ω i) from rfl,
      ← Measure.map_map hw0_meas (measurable_pi_apply i), hpi]
    exact lem_density_concrete (by omega : 0 < m) hx
  have hthm := thm_fpcsa F hx hm hW_meas hW_indep hW_law
  exact ⟨hthm.1, hthm.2.1⟩

end EstimatorAnalysis

end Papers.arxiv_2310_14977
