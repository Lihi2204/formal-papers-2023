module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.MinDegreeAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 3.2: Asymptotic Threshold for Minimum Degree at Least $\ell$

Multi-phase differential-equation induction, hitting-time lower bound via greedy optimality, and
asymptotic threshold identity $\tau_{\mathcal{P}_\ell}(k) = c_{\ell,k} \ge \ell/2$ (Theorem 3.2)
under standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł
Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `semiRandomTau_minDegreeProp_zero`: trivial base case $\tau_{\mathcal{P}_0}(k) = 0$ for
  $k \ge 1$.
* `semiRandomTau_minDegreeProp_eq`: Theorem 3.2 establishing $\tau_{\mathcal{P}_\ell}(k) =
  c_{\ell,k}$ for every $\ell \in \mathbb{N}$ and $k \ge 1$.
* `minDegThreshold_ge`: deterministic deficit lower bound $\ell / 2 \le c_{\ell,k}$.

## Source correspondence

Source file: `main.tex`:
* Section 3.2 (`\label{sec:min_degree_analysis}`, lines 304--340): Theorem 3.2
  (`semiRandomTau_minDegreeProp_zero`, `semiRandomTau_minDegreeProp_eq`, `minDegThreshold_ge`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Base Case `ℓ = 0` -/

section BaseCase

/-- For `ℓ = 0` and every `k ≥ 1`, the semi-random minimum-degree threshold is `0`. -/
theorem semiRandomTau_minDegreeProp_zero (k : ℕ) (hk : 1 ≤ k) :
    semiRandomTau (minDegreeProp 0) k = 0 := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  refine le_antisymm ?_ zero_le
  refine (semiRandomTau_le_of_aas (isMonotoneGraphProp_minDegreeProp 0)
    (fun n _ ↦ greedyMinDegStrategy n k) (fun _ ↦ 0) (c := 0)
    (Eventually.of_forall fun _ ↦ by simp) ?_).trans_eq ENNReal.ofReal_zero
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hn, ↓reduceDIte]
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [(greedyMinDegStrategy n k).probGraph_zero (minDegreeProp 0),
    ite_eq_left_iff.mpr fun h ↦ (h (minDegreeProp_zero _)).elim]

end BaseCase

/-! ### Section 2: Prefix Algebra, Stopping Time, and Phase Schedules -/

section Helpers

private lemma append_elim0 {α : Type*} {t₀ : ℕ} (u : Fin t₀ → α) :
    Fin.append u (Fin.elim0 : Fin 0 → α) = u := by
  funext i
  have hi : i = Fin.castAdd 0 ⟨i.1, i.2⟩ := Fin.ext rfl
  rw [hi, Fin.append_left]
  rfl

private lemma trajEdgePrefix_eq_fun {n k s : ℕ} (ω : ℕ → StepSample n k) :
    SemiRandomStrategy.trajEdgePrefix s ω = fun u : Fin s ↦ trajEdges ω u := by
  funext u
  exact SemiRandomStrategy.trajEdgePrefix_apply s ω u

private lemma trajEdgePrefix_succ {n k : ℕ} (s : ℕ) (ω : ℕ → StepSample n k) :
    SemiRandomStrategy.trajEdgePrefix (s + 1) ω =
      Fin.snoc (α := fun _ ↦ Fin n × Fin n)
        (SemiRandomStrategy.trajEdgePrefix s ω) (trajEdges ω s) := by
  funext i
  exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

private lemma trajEdgePrefix_castLE {n k s t : ℕ} (h : s ≤ t) (ω : ℕ → StepSample n k) :
    SemiRandomStrategy.trajEdgePrefix s ω =
      SemiRandomStrategy.trajEdgePrefix t ω ∘ Fin.castLE h := by
  funext i
  simp only [Function.comp_apply, SemiRandomStrategy.trajEdgePrefix_apply, Fin.val_castLE]

private lemma append_snoc' {α : Type*} {m r : ℕ} (u : Fin m → α) (v : Fin r → α) (x : α) :
    Fin.append u (Fin.snoc (α := fun _ ↦ α) v x) =
      Fin.snoc (α := fun _ ↦ α) (Fin.append u v) x := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left,
      show Fin.castAdd (r + 1) a = (Fin.castAdd r a).castSucc from Fin.ext rfl,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases (by
      rw [Fin.snoc_last,
        show Fin.natAdd m (Fin.last r) = Fin.last (m + r) from Fin.ext rfl, Fin.snoc_last])
      (fun c ↦ by
        rw [Fin.snoc_castSucc,
          show Fin.natAdd m c.castSucc = (Fin.natAdd m c).castSucc from Fin.ext rfl,
          Fin.snoc_castSucc, Fin.append_right]) b

private lemma minDegCountHist_congr {n t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (h₁ : Fin t₁ → Fin n × Fin n) (h₂ : Fin t₂ → Fin n × Fin n)
    (heq : ∀ j : Fin t₁, h₁ j = h₂ (j.cast ht)) (i : ℕ) :
    minDegCountHist h₁ i = minDegCountHist h₂ i := by
  subst ht
  obtain rfl : h₁ = h₂ := funext heq
  rfl

private lemma abs_minDegCountHist_append_sub_le {n t₀ s₀ N : ℕ}
    (hist₀ : Fin t₀ → Fin n × Fin n) (hist₁ : Fin N → Fin n × Fin n) (hs₀ : s₀ ≤ N) (i : ℕ) :
    |minDegCountHist (Fin.append hist₀ hist₁) i -
        minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) i| ≤
      2 * ((N - s₀ : ℕ) : ℝ) := by
  have hgen : ∀ r : ℕ, ∀ hr : s₀ + r ≤ N,
      |minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr)) i -
          minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) i| ≤
        2 * (r : ℝ) := by
    intro r; induction r with
    | zero =>
      intro hr
      have heq : hist₁ ∘ Fin.castLE hr = hist₁ ∘ Fin.castLE hs₀ :=
        funext fun j ↦ congrArg hist₁ (Fin.ext rfl)
      rw [heq, sub_self, abs_zero]
      simp
    | succ r ih =>
      intro hr1
      have hr : s₀ + r < N := by omega
      have hsnoc : hist₁ ∘ Fin.castLE hr1 =
          Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hist₁ ∘ Fin.castLE hr.le)
            (hist₁ ⟨s₀ + r, hr⟩) := by
        funext j
        refine Fin.lastCases ?_ (fun _ ↦ by simp) j
        simp [show Fin.castLE hr1 (Fin.last (s₀ + r)) = ⟨s₀ + r, hr⟩ from Fin.ext rfl]
      have hstep := abs_minDegCountHist_snoc_sub_le
        (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr.le)) (hist₁ ⟨s₀ + r, hr⟩) i
      rw [← append_snoc', ← hsnoc] at hstep
      have hih := ih hr.le
      have htri : |minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr1)) i -
            minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) i| ≤
          |minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr1)) i -
            minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr.le)) i| +
          |minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hr.le)) i -
            minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀)) i| :=
        abs_sub_le _ _ _
      push_cast
      linarith
  have hle : s₀ + (N - s₀) ≤ N := by omega
  have hres := hgen (N - s₀) hle
  have heq : minDegCountHist (Fin.append hist₀ hist₁) i =
      minDegCountHist (Fin.append hist₀ (hist₁ ∘ Fin.castLE hle)) i := by
    have ht : t₀ + N = t₀ + (s₀ + (N - s₀)) := by omega
    have hN : N = s₀ + (N - s₀) := by omega
    refine minDegCountHist_congr ht _ _ (fun j ↦ ?_) i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · rw [show (Fin.castAdd N a).cast ht = Fin.castAdd (s₀ + (N - s₀)) a from Fin.ext rfl,
        Fin.append_left, Fin.append_left]
    · rw [show (Fin.natAdd t₀ b).cast ht = Fin.natAdd t₀ (b.cast hN) from Fin.ext rfl,
        Fin.append_right, Fin.append_right, Function.comp_apply]
      exact congrArg hist₁ (Fin.ext rfl)
  rwa [← heq] at hres

private noncomputable def phaseStopTime {n k t₀ : ℕ} (hist₀ : Fin t₀ → Fin n × Fin n)
    (q : ℕ) (ω : ℕ → StepSample n k) : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ s : ℕ, x = s ∧
    minDegCountNat (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s ω)) q < 4}

private lemma phaseStopTime_le_coe_iff {n k t₀ : ℕ} (hist₀ : Fin t₀ → Fin n × Fin n)
    (q : ℕ) (ω : ℕ → StepSample n k) (t : ℕ) :
    phaseStopTime hist₀ q ω ≤ (t : WithTop ℕ) ↔
      ∃ s ≤ t, minDegCountNat
        (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s ω)) q < 4 := by
  refine ⟨fun hle ↦ ?_, fun ⟨s, hst, hs⟩ ↦
    (sInf_le (Set.mem_ofPred_eq.mpr ⟨s, rfl, hs⟩)).trans (Nat.cast_le.mpr hst)⟩
  by_contra! hnone
  have hgt : ((t + 1 : ℕ) : WithTop ℕ) ≤ phaseStopTime hist₀ q ω := by
    refine le_sInf fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    rcases hx with ⟨s, rfl, hs⟩
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hst ↦
      not_le_of_gt hs (hnone s hst)))
  exact absurd (hgt.trans hle) (by norm_cast; omega)

private lemma measurableSet_edgeFiltration_of_prefix {n k t : ℕ}
    (P : (Fin t → Fin n × Fin n) → Prop) :
    MeasurableSet[SemiRandomStrategy.edgeFiltration n k t]
      {ω | P (SemiRandomStrategy.trajEdgePrefix t ω)} := by
  classical
  let f : ∀ s : ℕ, (Fin s → Fin n × Fin n) → ℝ := fun s h ↦
    if hs : s = t then (if P (hs ▸ h) then (1 : ℝ) else 0) else 0
  have hm : Measurable[SemiRandomStrategy.edgeFiltration n k t]
      (fun ω ↦ f t (SemiRandomStrategy.trajEdgePrefix t ω)) :=
    (SemiRandomStrategy.stronglyAdapted_edgeFiltration_of_hist f t).measurable
  have hpre : {ω : ℕ → StepSample n k | P (SemiRandomStrategy.trajEdgePrefix t ω)} =
      (fun ω ↦ f t (SemiRandomStrategy.trajEdgePrefix t ω)) ⁻¹' {1} := by
    ext ω
    simp [f]
  rw [hpre]
  exact hm (measurableSet_singleton 1)

private lemma isStoppingTime_phaseStopTime {n k t₀ : ℕ} (hist₀ : Fin t₀ → Fin n × Fin n)
    (q : ℕ) : IsStoppingTime (SemiRandomStrategy.edgeFiltration n k) (phaseStopTime hist₀ q) := by
  intro t
  have heq : {ω : ℕ → StepSample n k | phaseStopTime hist₀ q ω ≤ (t : WithTop ℕ)} =
      ⋃ s ∈ Finset.Iic t, {ω | minDegCountNat
        (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s ω)) q < 4} := by
    ext ω
    simp [phaseStopTime_le_coe_iff]
  change MeasurableSet[SemiRandomStrategy.edgeFiltration n k t]
    {ω : ℕ → StepSample n k | phaseStopTime hist₀ q ω ≤ (t : WithTop ℕ)}
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun s hs ↦ ?_
  have hst : s ≤ t := Finset.mem_Iic.mp hs
  have hset : {ω : ℕ → StepSample n k | minDegCountNat
      (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s ω)) q < 4} =
      {ω | minDegCountNat (Fin.append hist₀
        (SemiRandomStrategy.trajEdgePrefix t ω ∘ Fin.castLE hst)) q < 4} := by
    ext ω
    simp [trajEdgePrefix_castLE hst ω]
  rw [hset]
  exact measurableSet_edgeFiltration_of_prefix fun h₁ ↦
    minDegCountNat (Fin.append hist₀ (h₁ ∘ Fin.castLE hst)) q < 4

private lemma two_le_minDegCountNat_of_le_phaseStopTime {n k t₀ : ℕ}
    (hist₀ : Fin t₀ → Fin n × Fin n) (q : ℕ) (hinit4 : 4 ≤ minDegCountNat hist₀ q)
    {ω : ℕ → StepSample n k} {t : ℕ} (ht : (t : WithTop ℕ) ≤ phaseStopTime hist₀ q ω) :
    2 ≤ minDegCountNat (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix t ω)) q := by
  have h0 : minDegCountNat (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix 0 ω)) q =
      minDegCountNat hist₀ q := by
    have hp : SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) 0 ω = Fin.elim0 :=
      funext fun i ↦ i.elim0
    rw [hp, append_elim0]
  rcases lt_or_eq_of_le ht with hlt | heq
  · have hnot : ¬ phaseStopTime hist₀ q ω ≤ (t : WithTop ℕ) := not_le_of_gt hlt
    rw [phaseStopTime_le_coe_iff] at hnot
    push Not at hnot
    exact (by omega : 2 ≤ 4).trans (hnot t le_rfl)
  · have hle : phaseStopTime hist₀ q ω ≤ (t : WithTop ℕ) := heq.symm.le
    obtain ⟨s, hst, hs⟩ := (phaseStopTime_le_coe_iff hist₀ q ω t).mp hle
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hs0 : s = 0 := by omega
      subst hs0
      rw [h0] at hs
      omega
    · obtain ⟨r, hr_eq⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      subst hr_eq
      have hr_lt : (r : WithTop ℕ) < phaseStopTime hist₀ q ω := by
        rw [← heq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self r)
      have hnot : ¬ phaseStopTime hist₀ q ω ≤ (r : WithTop ℕ) := not_le_of_gt hr_lt
      rw [phaseStopTime_le_coe_iff] at hnot
      push Not at hnot
      have hr4 : 4 ≤ minDegCountNat
          (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix r ω)) q := hnot r le_rfl
      have hdiff := abs_minDegCountHist_snoc_sub_le
        (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix r ω)) (trajEdges ω r) q
      rw [← append_snoc', ← trajEdgePrefix_succ] at hdiff
      have hdiff' := abs_le.mp hdiff
      simp only [minDegCountHist_def] at hdiff'
      have hle_nat : minDegCountNat (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix r ω)) q ≤
          minDegCountNat
            (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix (r + 1) ω)) q + 2 := by
        exact_mod_cast (by linarith :
          (minDegCountNat (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix r ω)) q : ℝ) ≤
            (minDegCountNat
              (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix (r + 1) ω)) q : ℝ) + 2)
      omega

private lemma phaseStopTime_gt_of_good {n k t₀ : ℕ} (hist₀ : Fin t₀ → Fin n × Fin n)
    (q s₀ : ℕ) {ω : ℕ → StepSample n k}
    (hgood : ∀ t : ℕ, (t : WithTop ℕ) ≤ phaseStopTime hist₀ q ω → t ≤ s₀ →
      4 ≤ minDegCountNat (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix t ω)) q) :
    (s₀ : WithTop ℕ) < phaseStopTime hist₀ q ω := by
  by_contra! hle
  obtain ⟨s, _, hs⟩ := (phaseStopTime_le_coe_iff hist₀ q ω s₀).mp hle
  let S : Set ℕ :=
    {u : ℕ | minDegCountNat (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix u ω)) q < 4}
  have hSne : S.Nonempty := ⟨s, hs⟩
  let t : ℕ := sInf S
  have ht_mem : minDegCountNat
      (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix t ω)) q < 4 := Nat.sInf_mem hSne
  have ht_le_s : t ≤ s := Nat.sInf_le hs
  have ht_le_T : (t : WithTop ℕ) ≤ phaseStopTime hist₀ q ω := by
    refine le_sInf fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    rcases hx with ⟨u, rfl, hu⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hu)
  have hge4 := hgood t ht_le_T (ht_le_s.trans (by assumption))
  omega

private noncomputable def phaseC0 (ℓ k : ℕ) : ℝ :=
  3 * Real.exp (minDegPhaseLipConst ℓ k : ℝ)

private lemma three_le_phaseC0 (ℓ k : ℕ) : 3 ≤ phaseC0 ℓ k := by
  rw [phaseC0]
  have h1 : 1 ≤ Real.exp (minDegPhaseLipConst ℓ k : ℝ) :=
    Real.one_le_exp (minDegPhaseLipConst ℓ k).2
  linarith

private noncomputable def phaseMul (ℓ k : ℕ) : ℝ :=
  (12 * minDegPhaseBound ℓ k + 3) * phaseC0 ℓ k + 3 * minDegPhaseBound ℓ k + 2

private lemma one_le_phaseMul (ℓ k : ℕ) : 1 ≤ phaseMul ℓ k := by
  rw [phaseMul]
  have hR := one_le_minDegPhaseBound ℓ k
  have hC := three_le_phaseC0 ℓ k
  nlinarith

private noncomputable def phaseConst (ℓ k q : ℕ) : ℝ :=
  minDegPhaseBound ℓ k * (phaseMul ℓ k) ^ q

private lemma minDegPhaseBound_le_phaseConst (ℓ k q : ℕ) :
    minDegPhaseBound ℓ k ≤ phaseConst ℓ k q := by
  rw [phaseConst]
  have h1 : 1 ≤ (phaseMul ℓ k) ^ q := one_le_pow₀ (one_le_phaseMul ℓ k)
  have hR : 0 ≤ minDegPhaseBound ℓ k := by linarith [one_le_minDegPhaseBound ℓ k]
  calc minDegPhaseBound ℓ k = minDegPhaseBound ℓ k * 1 := (mul_one _).symm
    _ ≤ minDegPhaseBound ℓ k * (phaseMul ℓ k) ^ q := mul_le_mul_of_nonneg_left h1 hR

private lemma one_le_phaseConst (ℓ k q : ℕ) : 1 ≤ phaseConst ℓ k q :=
  (one_le_minDegPhaseBound ℓ k).trans (minDegPhaseBound_le_phaseConst ℓ k q)

private noncomputable def phaseLam (ℓ k q n : ℕ) : ℝ :=
  phaseConst ℓ k q * (n : ℝ) ^ (-(1 / 4 : ℝ))

private lemma phaseLam_nonneg (ℓ k q n : ℕ) : 0 ≤ phaseLam ℓ k q n := by
  rw [phaseLam]
  exact mul_nonneg (by linarith [one_le_phaseConst ℓ k q]) (rpow_nonneg (Nat.cast_nonneg n) _)

private noncomputable def phaseSigma (ℓ k q n : ℕ) : ℝ :=
  minDegPhaseDur ℓ k q - 4 * phaseC0 ℓ k * phaseLam ℓ k q n

private noncomputable def phaseS0 (ℓ k q n : ℕ) : ℕ :=
  ⌊phaseSigma ℓ k q n * n⌋₊

private noncomputable def phaseBq (ℓ k q n : ℕ) : ℕ :=
  ⌈(minDegPhaseBound ℓ k * (4 * phaseC0 ℓ k * phaseLam ℓ k q n + 1 / n) +
    phaseC0 ℓ k * phaseLam ℓ k q n) * n⌉₊

private noncomputable def phaseNq (ℓ k q n : ℕ) : ℕ :=
  phaseS0 ℓ k q n + phaseBq ℓ k q n

private noncomputable def phaseStartStep (ℓ k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, n => phaseStartStep ℓ k q n + phaseNq ℓ k q n

private noncomputable def phaseErr (ℓ k q n : ℕ) : ℝ :=
  2 * (ℓ : ℝ) * Real.exp (-(n : ℝ) * (phaseLam ℓ k q n) ^ 2 / (8 * 1 * 2 ^ 2))

private lemma tendsto_rpow_neg_quarter :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_phaseLam (ℓ k q : ℕ) :
    Tendsto (phaseLam ℓ k q) atTop (nhds 0) := by
  change Tendsto (fun n : ℕ ↦ phaseConst ℓ k q * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0)
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := phaseConst ℓ k q)).mul tendsto_rpow_neg_quarter

private lemma tendsto_phaseSigma (ℓ k q : ℕ) :
    Tendsto (phaseSigma ℓ k q) atTop (nhds (minDegPhaseDur ℓ k q)) := by
  change Tendsto (fun n : ℕ ↦ minDegPhaseDur ℓ k q - 4 * phaseC0 ℓ k * phaseLam ℓ k q n)
    atTop (nhds (minDegPhaseDur ℓ k q))
  simpa only [mul_zero, sub_zero] using
    (tendsto_const_nhds (x := minDegPhaseDur ℓ k q)).sub
      ((tendsto_const_nhds (x := 4 * phaseC0 ℓ k)).mul (tendsto_phaseLam ℓ k q))

private lemma tendsto_one_div_natCast :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_natFloor_mul_div {f : ℕ → ℝ} {c : ℝ} (_hc : 0 ≤ c)
    (hf : Tendsto f atTop (nhds c)) (hnn : ∀ᶠ n in atTop, 0 ≤ f n) :
    Tendsto (fun n : ℕ ↦ ((⌊f n * n⌋₊ : ℕ) : ℝ) / n) atTop (nhds c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hf.sub tendsto_one_div_natCast) hf ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hnn] with n hn _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt := Nat.lt_floor_add_one (f n * n)
    have h1n : (1 : ℝ) / n * n = 1 := one_div_mul_cancel hn_pos.ne'
    rw [le_div_iff₀ hn_pos, sub_mul, h1n]
    linarith
  · filter_upwards [eventually_gt_atTop 0, hnn] with n hn hfn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (mul_nonneg hfn hn_pos.le)

private lemma tendsto_natCeil_mul_div_zero {g : ℕ → ℝ}
    (hg : Tendsto g atTop (nhds 0)) (hnn : ∀ᶠ n in atTop, 0 ≤ g n) :
    Tendsto (fun n : ℕ ↦ ((⌈g n * n⌉₊ : ℕ) : ℝ) / n) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hg.add tendsto_one_div_natCast) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  · filter_upwards [eventually_gt_atTop 0, hnn] with n hn hgn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hgn hn_pos.le)
    have h1n : (1 : ℝ) / n * n = 1 := one_div_mul_cancel hn_pos.ne'
    rw [div_le_iff₀ hn_pos, add_mul, h1n]
    linarith

private lemma tendsto_phaseS0_div {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ) :
    Tendsto (fun n : ℕ ↦ (phaseS0 ℓ k q n : ℝ) / n) atTop (nhds (minDegPhaseDur ℓ k q)) := by
  have hΔx := (minDegPhase_ode_props (ℓ := ℓ) hk hq).2.1
  refine tendsto_natFloor_mul_div hΔx.le (tendsto_phaseSigma ℓ k q) ?_
  filter_upwards [(tendsto_phaseSigma ℓ k q).eventually (lt_mem_nhds hΔx)] with n hn
  exact hn.le

private lemma tendsto_phaseBq_div (ℓ k q : ℕ) :
    Tendsto (fun n : ℕ ↦ (phaseBq ℓ k q n : ℝ) / n) atTop (nhds 0) := by
  let g : ℕ → ℝ := fun n ↦ minDegPhaseBound ℓ k *
    (4 * phaseC0 ℓ k * phaseLam ℓ k q n + 1 / n) + phaseC0 ℓ k * phaseLam ℓ k q n
  have hg : Tendsto g atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 4 * phaseC0 ℓ k * phaseLam ℓ k q n + (1 : ℝ) / n)
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_phaseLam ℓ k q)).add tendsto_one_div_natCast
    simpa [g] using (tendsto_const_nhds.mul h1).add
      (tendsto_const_nhds.mul (tendsto_phaseLam ℓ k q))
  refine tendsto_natCeil_mul_div_zero hg (Eventually.of_forall fun n ↦ ?_)
  have hR : 0 ≤ minDegPhaseBound ℓ k := by linarith [one_le_minDegPhaseBound ℓ k]
  have hC : 0 ≤ phaseC0 ℓ k := by linarith [three_le_phaseC0 ℓ k]
  have hL : 0 ≤ phaseLam ℓ k q n := phaseLam_nonneg ℓ k q n
  positivity

private lemma tendsto_phaseNq_div {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ) :
    Tendsto (fun n : ℕ ↦ (phaseNq ℓ k q n : ℝ) / n) atTop (nhds (minDegPhaseDur ℓ k q)) := by
  have h := (tendsto_phaseS0_div hk hq).add (tendsto_phaseBq_div ℓ k q)
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [phaseNq, Nat.cast_add, add_div]

private lemma tendsto_phaseStartStep_div {ℓ k : ℕ} (hk : 1 ≤ k) :
    ∀ {q : ℕ}, q ≤ ℓ →
      Tendsto (fun n : ℕ ↦ (phaseStartStep ℓ k q n : ℝ) / n) atTop
        (nhds (minDegPhaseStart ℓ k q))
  | 0, _ => by simp [phaseStartStep, minDegPhaseStart_zero]
  | q + 1, hq1 => by
    have ih := tendsto_phaseStartStep_div hk (by omega : q ≤ ℓ)
    have hNq := tendsto_phaseNq_div hk (by omega : q < ℓ)
    rw [minDegPhaseStart_succ]
    refine (ih.add hNq).congr fun n ↦ ?_
    simp only [phaseStartStep, Nat.cast_add, add_div]

private lemma tendsto_phaseErr (ℓ k q : ℕ) :
    Tendsto (phaseErr ℓ k q) atTop (nhds 0) := by
  have hexp_arg : Tendsto (fun n : ℕ ↦ -(n : ℝ) * (phaseLam ℓ k q n) ^ 2 / (8 * 1 * 2 ^ 2))
      atTop atBot := by
    have hconst : (0 : ℝ) < (phaseConst ℓ k q) ^ 2 / 32 := by
      have h1 := one_le_phaseConst ℓ k q; positivity
    have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ -((phaseConst ℓ k q) ^ 2 / 32 * (n : ℝ) ^ (1 / 2 : ℝ)))
        atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop hconst)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow : (n : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2,
        ← Real.rpow_mul hn_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    rw [phaseLam, mul_pow]
    calc -((phaseConst ℓ k q) ^ 2 / 32 * (n : ℝ) ^ (1 / 2 : ℝ))
        = -((phaseConst ℓ k q) ^ 2 / 32 * ((n : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)) := by
          rw [hrpow]
      _ = -(n : ℝ) * ((phaseConst ℓ k q) ^ 2 * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) /
          (8 * 1 * 2 ^ 2) := by ring
  change Tendsto (fun n : ℕ ↦
      2 * (ℓ : ℝ) * Real.exp (-(n : ℝ) * (phaseLam ℓ k q n) ^ 2 / (8 * 1 * 2 ^ 2)))
    atTop (nhds 0)
  simpa only [mul_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := 2 * (ℓ : ℝ))).mul (Real.tendsto_exp_atBot.comp hexp_arg)

private lemma eventually_phaseLargeN {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      phaseC0 ℓ k * phaseLam ℓ k q n < 1 / 2 ∧
      4 * phaseC0 ℓ k * phaseLam ℓ k q n < minDegPhaseDur ℓ k q ∧
      4 ≤ phaseC0 ℓ k * phaseLam ℓ k q n * n ∧
      minDegPhaseBound ℓ k / n ≤ phaseLam ℓ k q n := by
  have hΔx := (minDegPhase_ode_props (ℓ := ℓ) hk hq).2.1
  have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have h2 : ∀ᶠ n : ℕ in atTop, phaseC0 ℓ k * phaseLam ℓ k q n < 1 / 2 :=
    ((tendsto_const_nhds (x := phaseC0 ℓ k)).mul (tendsto_phaseLam ℓ k q)).eventually
      (by simpa only [mul_zero] using gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h3 : ∀ᶠ n : ℕ in atTop, 4 * phaseC0 ℓ k * phaseLam ℓ k q n < minDegPhaseDur ℓ k q :=
    ((tendsto_const_nhds (x := 4 * phaseC0 ℓ k)).mul (tendsto_phaseLam ℓ k q)).eventually
      (by simpa only [mul_zero] using gt_mem_nhds hΔx)
  have h4 : ∀ᶠ n : ℕ in atTop, 4 ≤ phaseC0 ℓ k * phaseLam ℓ k q n * n := by
    have hpos : 0 < phaseC0 ℓ k * phaseConst ℓ k q := by
      have hC := three_le_phaseC0 ℓ k; have hP := one_le_phaseConst ℓ k q; positivity
    have hpow : Tendsto (fun n : ℕ ↦ phaseC0 ℓ k * phaseConst ℓ k q * (n : ℝ) ^ (3 / 4 : ℝ))
        atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hpos
    filter_upwards [eventually_gt_atTop 0, hpow.eventually (eventually_ge_atTop (4 : ℝ))] with
      n hn hge
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) ^ (-(1 / 4 : ℝ)) * n = (n : ℝ) ^ (3 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    rw [phaseLam]
    calc (4 : ℝ) ≤ phaseC0 ℓ k * phaseConst ℓ k q * (n : ℝ) ^ (3 / 4 : ℝ) := hge
      _ = phaseC0 ℓ k * (phaseConst ℓ k q * (n : ℝ) ^ (-(1 / 4 : ℝ))) * n := by
          rw [← hmul]; ring
  filter_upwards [h1, h2, h3, h4] with n hn1 hn2 hn3 hn4
  refine ⟨hn1, hn2, hn3, hn4, ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hrpow_le : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hR_le := minDegPhaseBound_le_phaseConst ℓ k q
  have hR_nn : 0 ≤ minDegPhaseBound ℓ k := by linarith [one_le_minDegPhaseBound ℓ k]
  rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), phaseLam]
  exact mul_le_mul hR_le hrpow_le (rpow_nonneg (Nat.cast_nonneg n) _)
    (by linarith [one_le_phaseConst ℓ k q])

private lemma abs_minDegPhaseSol_sub_le {ℓ k q : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ minDegPhaseDur ℓ k q) (i : Fin ℓ) :
    |minDegPhaseSol ℓ k q b i - minDegPhaseSol ℓ k q a i| ≤ minDegPhaseBound ℓ k * (b - a) := by
  obtain ⟨hmax, hΔx_pos, _, _, _, _, _, hdom⟩ := minDegPhase_ode_props (ℓ := ℓ) hk hq
  have hsol : IsODESystemSolOn (minDegPhaseField ℓ k q) (minDegDomain ℓ)
      (minDegPhaseInit ℓ k q) (minDegPhaseDur ℓ k q) (minDegPhaseSol ℓ k q) :=
    hmax.isODESystemSolOn_of_infDist_frontier_ge hΔx_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      fun s hs ↦ (hdom s ⟨hs.1, hs.2.le⟩).2.2.2.2
  obtain ⟨_, _, hcont, hmem, hderiv⟩ := isODESystemSolOn_iff.mp hsol
  have hcont_i : ContinuousOn (fun u ↦ minDegPhaseSol ℓ k q u i) (Set.Icc a b) :=
    (continuous_apply i).comp_continuousOn
      (hcont.mono fun u hu ↦ ⟨ha.trans hu.1, hu.2.trans hb⟩)
  have hderiv_i : ∀ x ∈ Set.Ico a b,
      HasDerivWithinAt (fun u ↦ minDegPhaseSol ℓ k q u i)
        (minDegPhaseField ℓ k q i (x, minDegPhaseSol ℓ k q x)) (Set.Ici x) x := fun x hx ↦ by
    have hx0 : x ∈ Set.Ico 0 (minDegPhaseDur ℓ k q) := ⟨ha.trans hx.1, hx.2.trans_le hb⟩
    exact ((hderiv x hx0 i).mono (Set.Ico_subset_Ico_left hx0.1)).mono_of_mem_nhdsWithin <|
      Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici x) (Iio_mem_nhds hx0.2))
        fun _ hs ↦ ⟨hs.1, hs.2⟩
  have hbd : ∀ x ∈ Set.Ico a b,
      ‖minDegPhaseField ℓ k q i (x, minDegPhaseSol ℓ k q x)‖ ≤ minDegPhaseBound ℓ k :=
    fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_minDegPhaseField_le ℓ k q i (hmem x ⟨ha.trans hx.1, hx.2.trans_le hb⟩)
  simpa only [Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_right_le_segment hcont_i hderiv_i hbd b ⟨hab, le_rfl⟩

end Helpers

/-! ### Section 3: Single-Phase Probabilistic Transfer via Exact `δ = 0` Stopping Time -/

section SinglePhase

private def PhaseStateOK (ℓ k q n t : ℕ) (hist : Fin t → Fin n × Fin n) : Prop :=
  minDegreeProp q (semiRandomGraphOfHist hist) ∧
  ∀ i : Fin ℓ, |minDegCountHist hist i.1 - minDegPhaseInit ℓ k q i * n| ≤ phaseLam ℓ k q n * n

private noncomputable def phaseGoodEvent (ℓ k q n t₀ : ℕ)
    (hist₀ : Fin t₀ → Fin n × Fin n) : Set (ℕ → StepSample n k) :=
  {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ phaseStopTime hist₀ q ω → t ≤ phaseS0 ℓ k q n →
    ∀ j : Fin ℓ,
      |minDegCountHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix t ω)) j.1 -
        minDegPhaseSol ℓ k q ((t : ℝ) / n) j * n| <
          phaseC0 ℓ k * phaseLam ℓ k q n * n}

private lemma single_phase_dem {ℓ k q n t₀ : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    [NeZero n] (hn2 : phaseC0 ℓ k * phaseLam ℓ k q n < 1 / 2)
    (hn3 : 4 * phaseC0 ℓ k * phaseLam ℓ k q n < minDegPhaseDur ℓ k q)
    (hn4 : 4 ≤ phaseC0 ℓ k * phaseLam ℓ k q n * n)
    (hn5 : minDegPhaseBound ℓ k / n ≤ phaseLam ℓ k q n)
    (hist₀ : Fin t₀ → Fin n × Fin n) (hstart : PhaseStateOK ℓ k q n t₀ hist₀) :
    let _ : NeZero k := ⟨by omega⟩
    let S_after := (greedyMinDegStrategy n k).afterHist t₀ hist₀
    1 - phaseErr ℓ k q n ≤ S_after.trajMeasure.real (phaseGoodEvent ℓ k q n t₀ hist₀) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  set S_after := (greedyMinDegStrategy n k).afterHist t₀ hist₀
  set y := minDegPhaseSol ℓ k q
  set Δx := minDegPhaseDur ℓ k q
  set y₀ := minDegPhaseInit ℓ k q
  set L : ℝ := (minDegPhaseLipConst ℓ k : ℝ)
  set R : ℝ := minDegPhaseBound ℓ k
  set lam := phaseLam ℓ k q n
  set σ₀ := phaseSigma ℓ k q n
  obtain ⟨hmax, hΔx_pos, hΔx_le1, _, _, _, hΔx_sub_le, hdom⟩ :=
    minDegPhase_ode_props (ℓ := ℓ) hk hq
  have hy0_eq : y 0 = y₀ := (isMaximalODESystemSol_iff.mp hmax).2.1
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀, Δx, phaseSigma]; linarith only [hn3]
  have hσ_le_Δx : σ₀ ≤ Δx := by
    dsimp [σ₀, Δx, phaseSigma]
    have hprod : 0 ≤ 4 * phaseC0 ℓ k * phaseLam ℓ k q n :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [three_le_phaseC0 ℓ k]))
        (phaseLam_nonneg ℓ k q n)
    linarith only [hprod]
  have hσ₀_le1 : σ₀ ≤ 1 := hσ_le_Δx.trans hΔx_le1
  have hC0_eq : 3 * lam * Real.exp (L * 1) = phaseC0 ℓ k * lam := by
    dsimp [phaseC0, L]; ring
  have hinit_q : 4 ≤ minDegCountNat hist₀ q := by
    have hy0_q : Δx ≤ y₀ ⟨q, hq⟩ := by
      have h0 := hΔx_sub_le 0 ⟨le_rfl, hΔx_pos.le⟩
      change Δx - 0 ≤ y 0 ⟨q, hq⟩ at h0
      rw [sub_zero, hy0_eq] at h0
      exact h0
    have hbd := (abs_le.mp (hstart.2 ⟨q, hq⟩)).1
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : lam * n ≤ phaseC0 ℓ k * lam * n :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (phaseLam_nonneg ℓ k q n)
          (by linarith only [three_le_phaseC0 ℓ k]))
        hn_nn
    have h2 : 4 * phaseC0 ℓ k * lam * n ≤ Δx * n :=
      mul_le_mul_of_nonneg_right hn3.le hn_nn
    have h3 : minDegCountHist hist₀ q ≥ 12 := by
      linarith only [hbd, mul_le_mul_of_nonneg_right hy0_q hn_nn, h1, h2, hn4]
    rw [minDegCountHist_def] at h3
    exact_mod_cast (by linarith only [h3] : (4 : ℝ) ≤ (minDegCountNat hist₀ q : ℝ))
  let T := phaseStopTime (n := n) (k := k) hist₀ q
  let Y_hist : Fin ℓ → ∀ s : ℕ, (Fin s → Fin n × Fin n) → ℝ :=
    fun i _ hist₁ ↦ minDegCountHist (Fin.append hist₀ hist₁) i.1
  have hF_lip : ∀ j : Fin ℓ, ∀ p ∈ minDegDomain ℓ, ∀ p' ∈ minDegDomain ℓ,
      |minDegPhaseField ℓ k q j p - minDegPhaseField ℓ k q j p'| ≤ L * dist p p' :=
    fun j p hp p' hp' ↦ by
      simpa only [Real.dist_eq] using
        (lipschitzOnWith_iff_dist_le_mul.mp
          (lipschitzOnWith_minDegPhaseField ℓ k q j)) p hp p' hp'
  have hF_bdd : ∀ j : Fin ℓ, ∀ p ∈ minDegDomain ℓ, p.1 ∈ Set.Icc 0 (1 : ℝ) →
      |minDegPhaseField ℓ k q j p| ≤ R := fun j p hp _ ↦ abs_minDegPhaseField_le ℓ k q j hp
  have hlam_cond : (0 : ℝ) * (if 0 < L then min (1 : ℝ) L⁻¹ else 1) + R / n ≤ lam := by
    simpa [zero_mul, zero_add] using hn5
  have hinit_cond : ∀ j : Fin ℓ, |Y_hist j 0 Fin.elim0 - y₀ j * n| ≤ lam * n := fun j ↦ by
    simpa [Y_hist, append_elim0] using hstart.2 j
  have hB_bdd : ∀ t (j : Fin ℓ) (hist : Fin t → Fin n × Fin n) uv, True →
      |Y_hist j (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) - Y_hist j t hist| ≤
        (2 : ℝ) := fun t j hist uv _ ↦ by
    dsimp only [Y_hist]
    rw [append_snoc']
    exact abs_minDegCountHist_snoc_sub_le (Fin.append hist₀ hist) uv j.1
  have hmin_append : ∀ {s : ℕ} (hist₁ : Fin s → Fin n × Fin n),
      minDegreeProp q (semiRandomGraphOfHist (Fin.append hist₀ hist₁)) := fun {s} hist₁ ↦ by
    have hsub := semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.le_add_right t₀ s)
      (Fin.append hist₀ hist₁)
    have hcast : (Fin.append hist₀ hist₁) ∘ Fin.castLE (Nat.le_add_right t₀ s) = hist₀ :=
      funext fun i ↦ Fin.append_left hist₀ hist₁ i
    rw [hcast] at hsub
    exact (isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp q) hsub hstart.1
  have htrend : ∀ t : ℕ, ∀ j : Fin ℓ, ∀ hist : Fin t → Fin n × Fin n,
      (∃ ω, SemiRandomStrategy.trajEdgePrefix t ω = hist ∧ (t : WithTop ℕ) ≤ T ω ∧
        (t : WithTop ℕ) < domainExitTime n (minDegDomain ℓ)
          (fun i s ω' ↦ Y_hist i s (SemiRandomStrategy.trajEdgePrefix s ω')) ω) →
      |S_after.oneStepExp (fun h1 ↦ ({h | True}.indicator
          (fun h' ↦ Y_hist j (t + 1) h' - Y_hist j t hist)) h1) hist -
        minDegPhaseField ℓ k q j ((t : ℝ) / n, fun i ↦ Y_hist i t hist / n)| ≤ (0 : ℝ) := by
    rintro t j hist ⟨ω, hpre, htT, _⟩
    have hge2 : 2 ≤ minDegCountNat (Fin.append hist₀ hist) q := by
      rw [← hpre]
      exact two_le_minDegCountNat_of_le_phaseStopTime hist₀ q hinit_q htT
    have hind : (fun h1 : Fin (t + 1) → Fin n × Fin n ↦
        ({h | True}.indicator (fun h' ↦ Y_hist j (t + 1) h' - Y_hist j t hist)) h1) =
        fun h1 ↦ minDegCountHist (Fin.append hist₀ h1) j.1 -
          minDegCountHist (Fin.append hist₀ hist) j.1 := by
      funext h1; simp [Y_hist]
    rw [hind, greedy_oneStepExp_eq_phaseField hq hist₀ hist (hmin_append hist) hge2 j, sub_self,
      abs_zero]
  have hy_sol : IsODESystemSolOn (minDegPhaseField ℓ k q) (minDegDomain ℓ) y₀ σ₀ y :=
    hmax.isODESystemSolOn_of_infDist_frontier_ge hσ₀_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      fun s hs ↦ (hdom s ⟨hs.1, hs.2.le.trans hσ_le_Δx⟩).2.2.2.2
  have hdist : ∀ s ∈ Set.Ico 0 σ₀,
      3 * lam * Real.exp (L * 1) ≤ Metric.infDist (s, y s) (frontier (minDegDomain ℓ)) :=
    fun s hs ↦ by
      rw [hC0_eq]
      exact hn2.le.trans (hdom s ⟨hs.1, hs.2.le.trans hσ_le_Δx⟩).2.2.2.2
  have hdem := S_after.prob_differential_equation_method (isOpen_minDegDomain ℓ)
    (isBounded_minDegDomain ℓ) (minDegPhaseLipConst ℓ k).2 (one_le_minDegPhaseBound ℓ k)
    one_pos hF_lip hF_bdd Y_hist (isStoppingTime_phaseStopTime hist₀ q) le_rfl (by norm_num)
    le_rfl hlam_cond hinit_cond (fun _ _ ↦ True) hB_bdd
    (Good := Set.univ) (by simp) (fun _ _ _ _ _ ↦ trivial) htrend hσ₀_pos.le hσ₀_le1 hy_sol hdist
  have hLHS : 1 - phaseErr ℓ k q n =
      1 - 2 * (ℓ : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * 1 * 2 ^ 2)) - 0 := by
    simp only [phaseErr, sub_zero, lam]
  have hsub_ev : {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ phaseStopTime hist₀ q ω →
      t ≤ ⌊phaseSigma ℓ k q n * n⌋₊ → ∀ j : Fin ℓ,
        |Y_hist j t (SemiRandomStrategy.trajEdgePrefix t ω) - y ((t : ℝ) / n) j * n| <
          3 * lam * Real.exp ((minDegPhaseLipConst ℓ k : ℝ) * 1) * n} ⊆
      phaseGoodEvent ℓ k q n t₀ hist₀ := fun ω hω t htT hts₀ j ↦ by
    have h1 := hω t htT hts₀ j
    change |Y_hist j t (SemiRandomStrategy.trajEdgePrefix t ω) - y ((t : ℝ) / n) j * n| <
        3 * lam * Real.exp (L * 1) * n at h1
    rw [hC0_eq] at h1
    exact h1
  exact hLHS.trans_le (hdem.trans (measureReal_mono hsub_ev (measure_ne_top _ _)))

private lemma single_phase_stop_gt {ℓ k q n t₀ : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    [NeZero n] (hn3 : 4 * phaseC0 ℓ k * phaseLam ℓ k q n < minDegPhaseDur ℓ k q)
    (hn4 : 4 ≤ phaseC0 ℓ k * phaseLam ℓ k q n * n)
    (hist₀ : Fin t₀ → Fin n × Fin n) {ω : ℕ → StepSample n k}
    (hω : ω ∈ phaseGoodEvent ℓ k q n t₀ hist₀) :
    (phaseS0 ℓ k q n : WithTop ℕ) < phaseStopTime hist₀ q ω := by
  obtain ⟨_, hΔx_pos, _, _, _, _, hΔx_sub_le, _⟩ := minDegPhase_ode_props (ℓ := ℓ) hk hq
  have hσ₀_pos : 0 < phaseSigma ℓ k q n := by dsimp [phaseSigma]; linarith only [hn3]
  have hσ_le_Δx : phaseSigma ℓ k q n ≤ minDegPhaseDur ℓ k q := by
    dsimp [phaseSigma]
    have hprod : 0 ≤ 4 * phaseC0 ℓ k * phaseLam ℓ k q n :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [three_le_phaseC0 ℓ k]))
        (phaseLam_nonneg ℓ k q n)
    linarith only [hprod]
  refine phaseStopTime_gt_of_good hist₀ q (phaseS0 ℓ k q n) fun t htT hts₀ ↦ ?_
  have hbd := (abs_lt.mp (hω t htT hts₀ ⟨q, hq⟩)).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hts_real : (t : ℝ) ≤ phaseSigma ℓ k q n * n :=
    (Nat.cast_le.mpr hts₀).trans (Nat.floor_le (mul_nonneg hσ₀_pos.le hn_pos.le))
  have ht_real : (t : ℝ) / n ∈ Set.Icc 0 (minDegPhaseDur ℓ k q) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]
    exact hts_real.trans (mul_le_mul_of_nonneg_right hσ_le_Δx hn_pos.le)
  have hyq := hΔx_sub_le _ ht_real
  have hts_div : (t : ℝ) / n ≤ phaseSigma ℓ k q n := (div_le_iff₀ hn_pos).mpr hts_real
  have hyq_lb : 4 * phaseC0 ℓ k * phaseLam ℓ k q n ≤
      minDegPhaseSol ℓ k q ((t : ℝ) / n) ⟨q, hq⟩ := by
    have hdiff_σ : minDegPhaseDur ℓ k q - phaseSigma ℓ k q n =
        4 * phaseC0 ℓ k * phaseLam ℓ k q n := by
      dsimp [phaseSigma]; ring
    linarith only [hyq, hts_div, hdiff_σ]
  have hmul : 4 * phaseC0 ℓ k * phaseLam ℓ k q n * n ≤
      minDegPhaseSol ℓ k q ((t : ℝ) / n) ⟨q, hq⟩ * n :=
    mul_le_mul_of_nonneg_right hyq_lb hn_pos.le
  have hmin_hist : (4 : ℝ) ≤ minDegCountHist
      (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix t ω)) q := by
    linarith only [hbd, hmul, hn4]
  rw [minDegCountHist_def] at hmin_hist
  exact_mod_cast hmin_hist

private lemma single_phase_part1 {ℓ k q n t₀ : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    [NeZero n] (hn2 : phaseC0 ℓ k * phaseLam ℓ k q n < 1 / 2)
    (hn3 : 4 * phaseC0 ℓ k * phaseLam ℓ k q n < minDegPhaseDur ℓ k q)
    (hn4 : 4 ≤ phaseC0 ℓ k * phaseLam ℓ k q n * n)
    (hn5 : minDegPhaseBound ℓ k / n ≤ phaseLam ℓ k q n)
    (hist₀ : Fin t₀ → Fin n × Fin n) (hstart : PhaseStateOK ℓ k q n t₀ hist₀) :
    let _ : NeZero k := ⟨by omega⟩
    let S_after := (greedyMinDegStrategy n k).afterHist t₀ hist₀
    1 - phaseErr ℓ k q n ≤ (S_after.historyPMF (phaseS0 ℓ k q n)).toMeasure.real
        {h₁ | ¬ minDegreeProp (q + 1) (semiRandomGraphOfHist (Fin.append hist₀ h₁))} := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  set S_after := (greedyMinDegStrategy n k).afterHist t₀ hist₀
  set s₀ := phaseS0 ℓ k q n
  have hdem' := single_phase_dem hk hq hn2 hn3 hn4 hn5 hist₀ hstart
  have hGood_not_succ : ∀ ω ∈ phaseGoodEvent ℓ k q n t₀ hist₀,
      ¬ minDegreeProp (q + 1)
        (semiRandomGraphOfHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω))) := by
    intro ω hω hprop
    have hs_lt := single_phase_stop_gt hk hq hn3 hn4 hist₀ hω
    have hnot : ¬ phaseStopTime hist₀ q ω ≤ (s₀ : WithTop ℕ) := not_le_of_gt hs_lt
    rw [phaseStopTime_le_coe_iff] at hnot
    push Not at hnot
    have hge4 := hnot s₀ le_rfl
    have hpos : (Finset.univ.filter fun v : Fin n ↦
        (semiRandomGraphOfHist (Fin.append hist₀
          (SemiRandomStrategy.trajEdgePrefix s₀ ω))).degree v = q).Nonempty :=
      Finset.card_pos.mp (by rw [← minDegCountNat_def]; omega)
    obtain ⟨v, hv⟩ := hpos
    have hdeg := (Finset.mem_filter.mp hv).2
    have hge_q1 := (minDegreeProp_def (q + 1) _).mp hprop v (by simp)
    omega
  have hm_le : S_after.trajMeasure.real (phaseGoodEvent ℓ k q n t₀ hist₀) ≤
      S_after.trajMeasure.real {ω | ¬ minDegreeProp (q + 1) (semiRandomGraphOfHist
        (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω)))} :=
    measureReal_mono hGood_not_succ (measure_ne_top _ _)
  have heq_map : S_after.trajMeasure.real {ω | ¬ minDegreeProp (q + 1) (semiRandomGraphOfHist
      (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω)))} =
      (S_after.historyPMF s₀).toMeasure.real
        {h₁ | ¬ minDegreeProp (q + 1) (semiRandomGraphOfHist (Fin.append hist₀ h₁))} := by
    have hpre : {ω : ℕ → StepSample n k | ¬ minDegreeProp (q + 1) (semiRandomGraphOfHist
        (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω)))} =
        (fun ω (s : Fin s₀) ↦ trajEdges ω s) ⁻¹'
          {h₁ | ¬ minDegreeProp (q + 1) (semiRandomGraphOfHist (Fin.append hist₀ h₁))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, trajEdgePrefix_eq_fun]
    rw [Measure.real_def, hpre,
      ← Measure.map_apply (measurable_trajEdges_prefix s₀) MeasurableSet.of_discrete,
      S_after.map_trajEdges_trajMeasure s₀, Measure.real_def]
  exact hdem'.trans (hm_le.trans_eq heq_map)

private lemma single_phase_good_next {ℓ k q n t₀ : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    [NeZero n] (hn1 : 1 ≤ n)
    (hn3 : 4 * phaseC0 ℓ k * phaseLam ℓ k q n < minDegPhaseDur ℓ k q)
    (hn4 : 4 ≤ phaseC0 ℓ k * phaseLam ℓ k q n * n)
    (hist₀ : Fin t₀ → Fin n × Fin n) (hstart : PhaseStateOK ℓ k q n t₀ hist₀)
    {ω : ℕ → StepSample n k} (hω : ω ∈ phaseGoodEvent ℓ k q n t₀ hist₀)
    (hne : let _ : NeZero k := ⟨by omega⟩
      ((greedyMinDegStrategy n k).afterHist t₀ hist₀).historyPMF (phaseNq ℓ k q n)
        (SemiRandomStrategy.trajEdgePrefix (phaseNq ℓ k q n) ω) ≠ 0) :
    PhaseStateOK ℓ k (q + 1) n (t₀ + phaseNq ℓ k q n)
      (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix (phaseNq ℓ k q n) ω)) := by
  let _ : NeZero k := ⟨by omega⟩
  set y := minDegPhaseSol ℓ k q
  set Δx := minDegPhaseDur ℓ k q
  set R : ℝ := minDegPhaseBound ℓ k
  set lam := phaseLam ℓ k q n
  set σ₀ := phaseSigma ℓ k q n
  set s₀ := phaseS0 ℓ k q n
  set B_q := phaseBq ℓ k q n
  set N_q := phaseNq ℓ k q n
  obtain ⟨_, hΔx_pos, _, _, _, hy_Δx_zero, _, _⟩ := minDegPhase_ode_props (ℓ := ℓ) hk hq
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀, Δx, phaseSigma]; linarith only [hn3]
  have hσ_le_Δx : σ₀ ≤ Δx := by
    dsimp [σ₀, Δx, phaseSigma]
    have hprod : 0 ≤ 4 * phaseC0 ℓ k * phaseLam ℓ k q n :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [three_le_phaseC0 ℓ k]))
        (phaseLam_nonneg ℓ k q n)
    linarith only [hprod]
  set hist₁ := SemiRandomStrategy.trajEdgePrefix N_q ω
  have hgr := isGreedyHistPath_of_historyPMF_ne_zero hist₀ hist₁ hne
  have hs₀_le_N : s₀ ≤ N_q := Nat.le_add_right s₀ B_q
  have hcast_eq : hist₁ ∘ Fin.castLE hs₀_le_N = SemiRandomStrategy.trajEdgePrefix s₀ ω :=
    (trajEdgePrefix_castLE hs₀_le_N ω).symm
  have hs_lt := single_phase_stop_gt hk hq hn3 hn4 hist₀ hω
  have hs_diff : |minDegCountHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω))
      q - y ((s₀ : ℝ) / n) ⟨q, hq⟩ * n| < phaseC0 ℓ k * lam * n :=
    hω s₀ hs_lt.le le_rfl ⟨q, hq⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hs₀_real : (s₀ : ℝ) / n ∈ Set.Icc 0 Δx := by
    have hle : (s₀ : ℝ) ≤ σ₀ * n := Nat.floor_le (mul_nonneg hσ₀_pos.le hn_pos.le)
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]
    exact hle.trans (mul_le_mul_of_nonneg_right hσ_le_Δx hn_pos.le)
  have hΔx_sub_s0 : Δx - (s₀ : ℝ) / n < 4 * phaseC0 ℓ k * lam + 1 / n := by
    have hlt := Nat.lt_floor_add_one (σ₀ * n)
    have hlt' : σ₀ - 1 / n < (s₀ : ℝ) / n := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_pos]
      exact hlt
    dsimp [σ₀, Δx, phaseSigma] at hlt'
    linarith only [hlt']
  have hmvt_q : |y Δx ⟨q, hq⟩ - y ((s₀ : ℝ) / n) ⟨q, hq⟩| ≤
      R * (Δx - (s₀ : ℝ) / n) :=
    abs_minDegPhaseSol_sub_le hk hq hs₀_real.1 hs₀_real.2 le_rfl ⟨q, hq⟩
  have hy_s0_q : y ((s₀ : ℝ) / n) ⟨q, hq⟩ ≤ R * (4 * phaseC0 ℓ k * lam + 1 / n) := by
    change |y Δx ⟨q, hq⟩ - y ((s₀ : ℝ) / n) ⟨q, hq⟩| ≤ R * (Δx - (s₀ : ℝ) / n) at hmvt_q
    rw [show y Δx ⟨q, hq⟩ = 0 from hy_Δx_zero, zero_sub, abs_neg] at hmvt_q
    have hR_nn : 0 ≤ R := by linarith only [one_le_minDegPhaseBound ℓ k]
    have h1 : y ((s₀ : ℝ) / n) ⟨q, hq⟩ ≤ |y ((s₀ : ℝ) / n) ⟨q, hq⟩| := le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left hΔx_sub_s0.le hR_nn
    linarith only [h1, hmvt_q, hmul]
  have hcount_s0_le : minDegCountNat
      (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀_le_N)) q ≤ B_q := by
    rw [hcast_eq]
    have h1 := (abs_lt.mp hs_diff).2
    have h2 : minDegCountHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω)) q ≤
        (R * (4 * phaseC0 ℓ k * lam + 1 / n) + phaseC0 ℓ k * lam) * n := by
      have hmul : y ((s₀ : ℝ) / n) ⟨q, hq⟩ * n ≤
          R * (4 * phaseC0 ℓ k * lam + 1 / n) * n :=
        mul_le_mul_of_nonneg_right hy_s0_q hn_pos.le
      linarith only [h1, hmul]
    rw [minDegCountHist_def] at h2
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hD : s₀ + minDegCountNat (Fin.append hist₀ (hist₁ ∘ Fin.castLE hs₀_le_N)) q ≤ N_q := by
    dsimp [N_q, phaseNq, s₀, B_q] at *
    omega
  obtain ⟨r, hr, hhit⟩ := greedy_drain_hits_succ hgr hstart.1 hs₀_le_N hD
  have hmin_succ : minDegreeProp (q + 1) (semiRandomGraphOfHist (Fin.append hist₀ hist₁)) := by
    have hle_N : s₀ + r ≤ N_q := by omega
    have hsub := semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.add_le_add_left hle_N t₀)
      (Fin.append hist₀ hist₁)
    have hcast_r : (Fin.append hist₀ hist₁) ∘ Fin.castLE (Nat.add_le_add_left hle_N t₀) =
        Fin.append hist₀ (hist₁ ∘ Fin.castLE hle_N) := by
      funext j
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · rw [Function.comp_apply,
          show Fin.castLE (Nat.add_le_add_left hle_N t₀) (Fin.castAdd (s₀ + r) a) =
            Fin.castAdd N_q a from Fin.ext rfl,
          Fin.append_left, Fin.append_left]
      · rw [Function.comp_apply,
          show Fin.castLE (Nat.add_le_add_left hle_N t₀) (Fin.natAdd t₀ b) =
            Fin.natAdd t₀ (Fin.castLE hle_N b) from Fin.ext rfl,
          Fin.append_right, Fin.append_right, Function.comp_apply]
    rw [hcast_r] at hsub
    exact (isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp (q + 1)) hsub hhit
  refine ⟨hmin_succ, fun i ↦ ?_⟩
  have hinit_succ : minDegPhaseInit ℓ k (q + 1) i = y Δx i := by rw [minDegPhaseInit_succ]
  rw [hinit_succ]
  have hR_nn : 0 ≤ R := by linarith only [one_le_minDegPhaseBound ℓ k]
  have hB_nn : 0 ≤ (R * (4 * phaseC0 ℓ k * lam + 1 / n) + phaseC0 ℓ k * lam) * n := by
    have hC_nn : 0 ≤ phaseC0 ℓ k := by linarith only [three_le_phaseC0 ℓ k]
    have hL_nn := phaseLam_nonneg ℓ k q n
    positivity
  have hBq_lt := Nat.ceil_lt_add_one hB_nn
  have hBq_bd : (B_q : ℝ) ≤ (4 * R + 1) * phaseC0 ℓ k * lam * n + R + 1 := by
    have h1n : (1 / (n : ℝ)) * n = 1 := by field_simp [hn_pos.ne']
    have heq : (R * (4 * phaseC0 ℓ k * lam + 1 / n) + phaseC0 ℓ k * lam) * n =
        (4 * R + 1) * phaseC0 ℓ k * lam * n + R := by
      calc (R * (4 * phaseC0 ℓ k * lam + 1 / n) + phaseC0 ℓ k * lam) * n
          = (4 * R + 1) * phaseC0 ℓ k * lam * n + R * ((1 / (n : ℝ)) * n) := by ring
        _ = (4 * R + 1) * phaseC0 ℓ k * lam * n + R := by rw [h1n, mul_one]
    dsimp [B_q, phaseBq] at *
    linarith only [hBq_lt, heq]
  have hterm1 : |minDegCountHist (Fin.append hist₀ hist₁) i.1 -
      minDegCountHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω)) i.1| ≤
      2 * ((4 * R + 1) * phaseC0 ℓ k * lam * n + R + 1) := by
    have hsub := abs_minDegCountHist_append_sub_le hist₀ hist₁ hs₀_le_N i.1
    rw [hcast_eq] at hsub
    have hNsub : N_q - s₀ = B_q := by dsimp [N_q, phaseNq, s₀, B_q]; omega
    rw [hNsub] at hsub
    linarith only [hsub, hBq_bd]
  have hterm2 : |minDegCountHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω))
      i.1 - y ((s₀ : ℝ) / n) i * n| ≤ phaseC0 ℓ k * lam * n :=
    (hω s₀ hs_lt.le le_rfl i).le
  have hterm3 : |y ((s₀ : ℝ) / n) i * n - y Δx i * n| ≤
      4 * R * phaseC0 ℓ k * lam * n + R := by
    have hmvt_i := abs_minDegPhaseSol_sub_le hk hq hs₀_real.1 hs₀_real.2 le_rfl i
    rw [abs_sub_comm] at hmvt_i
    have hmul : |y ((s₀ : ℝ) / n) i - y Δx i| * n ≤
        R * (4 * phaseC0 ℓ k * lam + 1 / n) * n :=
      mul_le_mul_of_nonneg_right (hmvt_i.trans
        (mul_le_mul_of_nonneg_left hΔx_sub_s0.le hR_nn)) hn_pos.le
    have hfac : |y ((s₀ : ℝ) / n) i * n - y Δx i * n| =
        |y ((s₀ : ℝ) / n) i - y Δx i| * n := by
      rw [← sub_mul, abs_mul, abs_of_pos hn_pos]
    have h1n : (1 / (n : ℝ)) * n = 1 := by field_simp [hn_pos.ne']
    have heq : R * (4 * phaseC0 ℓ k * lam + 1 / n) * n =
        4 * R * phaseC0 ℓ k * lam * n + R := by
      calc R * (4 * phaseC0 ℓ k * lam + 1 / n) * n
          = 4 * R * phaseC0 ℓ k * lam * n + R * ((1 / (n : ℝ)) * n) := by ring
        _ = 4 * R * phaseC0 ℓ k * lam * n + R := by rw [h1n, mul_one]
    linarith only [hmul, hfac, heq]
  have hone_le_lamn : (1 : ℝ) ≤ lam * n := by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hrpow_ge1 : 1 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hmul : (n : ℝ) ^ (-(1 / 4 : ℝ)) * n = (n : ℝ) ^ (3 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hP := one_le_phaseConst ℓ k q
    dsimp [lam, phaseLam]
    calc (1 : ℝ) ≤ 1 * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith only [hrpow_ge1]
      _ ≤ phaseConst ℓ k q * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hP (by positivity)
      _ = phaseConst ℓ k q * (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by rw [← hmul]; ring
  have htri : |minDegCountHist (Fin.append hist₀ hist₁) i.1 - y Δx i * n| ≤
      |minDegCountHist (Fin.append hist₀ hist₁) i.1 -
        minDegCountHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω)) i.1| +
      |minDegCountHist (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix s₀ ω)) i.1 -
        y ((s₀ : ℝ) / n) i * n| +
      |y ((s₀ : ℝ) / n) i * n - y Δx i * n| :=
    (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)
  have hstep1 : |minDegCountHist (Fin.append hist₀ hist₁) i.1 - y Δx i * n| ≤
      ((12 * R + 3) * phaseC0 ℓ k) * lam * n + (3 * R + 2) := by
    calc |minDegCountHist (Fin.append hist₀ hist₁) i.1 - y Δx i * n|
        ≤ 2 * ((4 * R + 1) * phaseC0 ℓ k * lam * n + R + 1) + phaseC0 ℓ k * lam * n +
            (4 * R * phaseC0 ℓ k * lam * n + R) := by
          linarith only [htri, hterm1, hterm2, hterm3]
      _ = ((12 * R + 3) * phaseC0 ℓ k) * lam * n + (3 * R + 2) := by ring
  have hstep2 : 3 * R + 2 ≤ (3 * R + 2) * (lam * n) :=
    le_mul_of_one_le_right (by linarith only [hR_nn]) hone_le_lamn
  have hmul_lam : phaseLam ℓ k (q + 1) n = phaseMul ℓ k * lam := by
    dsimp [lam, phaseLam, phaseConst, phaseMul]
    rw [pow_succ]; ring
  rw [hmul_lam]
  have heq_mul : phaseMul ℓ k * lam * n =
      ((12 * R + 3) * phaseC0 ℓ k) * lam * n + (3 * R + 2) * (lam * n) := by
    dsimp [phaseMul, R]; ring
  linarith only [hstep1, hstep2, heq_mul]

private lemma single_phase_transfer {ℓ k q n t₀ : ℕ} (hk : 1 ≤ k) (hq : q < ℓ)
    [NeZero n] (hn1 : 1 ≤ n)
    (hn2 : phaseC0 ℓ k * phaseLam ℓ k q n < 1 / 2)
    (hn3 : 4 * phaseC0 ℓ k * phaseLam ℓ k q n < minDegPhaseDur ℓ k q)
    (hn4 : 4 ≤ phaseC0 ℓ k * phaseLam ℓ k q n * n)
    (hn5 : minDegPhaseBound ℓ k / n ≤ phaseLam ℓ k q n)
    (hist₀ : Fin t₀ → Fin n × Fin n) (hstart : PhaseStateOK ℓ k q n t₀ hist₀) :
    let _ : NeZero k := ⟨by omega⟩
    let S_after := (greedyMinDegStrategy n k).afterHist t₀ hist₀
    1 - phaseErr ℓ k q n ≤ (S_after.historyPMF (phaseS0 ℓ k q n)).toMeasure.real
        {h₁ | ¬ minDegreeProp (q + 1) (semiRandomGraphOfHist (Fin.append hist₀ h₁))} ∧
      1 - phaseErr ℓ k q n ≤ (S_after.historyPMF (phaseNq ℓ k q n)).toMeasure.real
        {h₁ | PhaseStateOK ℓ k (q + 1) n (t₀ + phaseNq ℓ k q n) (Fin.append hist₀ h₁)} := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  refine ⟨single_phase_part1 hk hq hn2 hn3 hn4 hn5 hist₀ hstart, ?_⟩
  set S_after := (greedyMinDegStrategy n k).afterHist t₀ hist₀
  set N_q := phaseNq ℓ k q n
  have hdem' := single_phase_dem hk hq hn2 hn3 hn4 hn5 hist₀ hstart
  let A : Set (ℕ → StepSample n k) :=
    {ω | PhaseStateOK ℓ k (q + 1) n (t₀ + N_q)
      (Fin.append hist₀ (SemiRandomStrategy.trajEdgePrefix N_q ω))}
  let BadZ : Set (ℕ → StepSample n k) :=
    {ω | S_after.historyPMF N_q (SemiRandomStrategy.trajEdgePrefix N_q ω) = 0}
  have hsub : phaseGoodEvent ℓ k q n t₀ hist₀ ⊆ A ∪ BadZ := fun ω hω ↦ by
    by_cases hz : S_after.historyPMF N_q (SemiRandomStrategy.trajEdgePrefix N_q ω) = 0
    · exact Or.inr hz
    · exact Or.inl (single_phase_good_next hk hq hn1 hn3 hn4 hist₀ hstart hω hz)
  have hBadZ_zero : S_after.trajMeasure BadZ = 0 := by
    let Z : Set (Fin N_q → Fin n × Fin n) := {h₁ | S_after.historyPMF N_q h₁ = 0}
    have hpre : BadZ = (fun ω (s : Fin N_q) ↦ trajEdges ω s) ⁻¹' Z := by
      ext ω
      simp only [BadZ, Z, Set.mem_preimage, Set.mem_ofPred_eq, trajEdgePrefix_eq_fun]
    rw [hpre, ← Measure.map_apply (measurable_trajEdges_prefix N_q) MeasurableSet.of_discrete,
      S_after.map_trajEdges_trajMeasure N_q, PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun h₁ _ ↦ ?_
    by_cases hh : h₁ ∈ Z
    · simp only [Set.indicator_of_mem hh]; exact hh
    · simp only [Set.indicator_of_notMem hh]
  have hm_le : S_after.trajMeasure.real (phaseGoodEvent ℓ k q n t₀ hist₀) ≤
      S_after.trajMeasure.real A := by
    rw [Measure.real_def, Measure.real_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    calc S_after.trajMeasure (phaseGoodEvent ℓ k q n t₀ hist₀)
        ≤ S_after.trajMeasure (A ∪ BadZ) := measure_mono hsub
      _ ≤ S_after.trajMeasure A + S_after.trajMeasure BadZ := measure_union_le A BadZ
      _ = S_after.trajMeasure A := by rw [hBadZ_zero, add_zero]
  have heq_map : S_after.trajMeasure.real A =
      (S_after.historyPMF N_q).toMeasure.real
        {h₁ | PhaseStateOK ℓ k (q + 1) n (t₀ + N_q) (Fin.append hist₀ h₁)} := by
    have hpre : A = (fun ω (s : Fin N_q) ↦ trajEdges ω s) ⁻¹'
        {h₁ | PhaseStateOK ℓ k (q + 1) n (t₀ + N_q) (Fin.append hist₀ h₁)} := by
      ext ω
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, trajEdgePrefix_eq_fun]
    rw [Measure.real_def, hpre,
      ← Measure.map_apply (measurable_trajEdges_prefix N_q) MeasurableSet.of_discrete,
      S_after.map_trajEdges_trajMeasure N_q, Measure.real_def]
  exact hdem'.trans (hm_le.trans_eq heq_map)

end SinglePhase

/-! ### Section 4: Multi-Phase Induction and Proof of Theorem 3.2 -/

section MainTheorem

private noncomputable def phaseReachProb (ℓ k : ℕ) (hk : 1 ≤ k) (q n : ℕ) : ℝ :=
  if h : 0 < n then
    let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
    let _ : NeZero k := ⟨by omega⟩
    ((greedyMinDegStrategy n k).historyPMF (phaseStartStep ℓ k q n)).toMeasure.real
      {hist | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist}
  else 0

private lemma tendsto_phaseReachProb {ℓ k : ℕ} (hk : 1 ≤ k) :
    ∀ {q : ℕ}, q ≤ ℓ → Tendsto (phaseReachProb ℓ k hk q) atTop (nhds 1)
  | 0, _ => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [phaseReachProb, hn, ↓reduceDIte]
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let _ : NeZero k := ⟨by omega⟩
    have hall : {hist : Fin (phaseStartStep ℓ k 0 n) → Fin n × Fin n |
        PhaseStateOK ℓ k 0 n (phaseStartStep ℓ k 0 n) hist} = Set.univ := by
      ext hist
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨minDegreeProp_zero _, fun i ↦ ?_⟩
      have hdeg0 : ∀ v : Fin n, (semiRandomGraphOfHist hist).degree v = 0 := fun v ↦ by
        have h0 : phaseStartStep ℓ k 0 n = 0 := rfl
        have hcard0 : ∀ (p : Fin (phaseStartStep ℓ k 0 n) → Prop) [DecidablePred p],
            (Finset.univ.filter p).card = 0 := fun p _ ↦
          Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun s _ ↦
            Fin.elim0 (s.cast h0))
        rw [degree_semiRandomGraphOfHist, hcard0, hcard0]
      have hcnt : minDegCountNat hist i.1 = if i.1 = 0 then n else 0 := by
        rw [minDegCountNat_def]
        by_cases hi0 : i.1 = 0
        · simp [hi0, hdeg0]
        · simp [hi0, hdeg0, Ne.symm hi0]
      rw [minDegCountHist_def, hcnt, minDegPhaseInit_zero]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, one_mul, sub_self, abs_zero]
        exact mul_nonneg (phaseLam_nonneg ℓ k 0 n) (Nat.cast_nonneg n)
      · simp only [hi0, ↓reduceIte, Nat.cast_zero, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (phaseLam_nonneg ℓ k 0 n) (Nat.cast_nonneg n)
    rw [hall, Measure.real_def, measure_univ, ENNReal.toReal_one]
  | q + 1, hq1 => by
    classical
    have ih := tendsto_phaseReachProb hk (by omega : q ≤ ℓ)
    have herr := tendsto_phaseErr ℓ k q
    have hprod : Tendsto (fun n ↦ (1 - phaseErr ℓ k q n) * phaseReachProb ℓ k hk q n)
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub herr).mul ih
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_phaseLargeN (ℓ := ℓ) hk (by omega : q < ℓ),
        eventually_gt_atTop 0] with n ⟨hn1, hn2, hn3, hn4, hn5⟩ hn0
      let _ : NeZero n := ⟨Nat.ne_of_gt hn0⟩
      let _ : NeZero k := ⟨by omega⟩
      simp only [phaseReachProb, hn0, ↓reduceDIte]
      have hsplit := historyPMF_measureReal_prefix_split (greedyMinDegStrategy n k)
        (phaseStartStep ℓ k q n) (phaseNq ℓ k q n)
        (fun hist₀ ↦ PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀)
        (fun hist₀ hist₁ ↦ PhaseStateOK ℓ k (q + 1) n (phaseStartStep ℓ k (q + 1) n)
          (Fin.append hist₀ hist₁))
      have hsub : {h : Fin (phaseStartStep ℓ k (q + 1) n) → Fin n × Fin n |
          PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) (h ∘ Fin.castAdd (phaseNq ℓ k q n)) ∧
          PhaseStateOK ℓ k (q + 1) n (phaseStartStep ℓ k (q + 1) n)
            (Fin.append (h ∘ Fin.castAdd (phaseNq ℓ k q n))
              (h ∘ Fin.natAdd (phaseStartStep ℓ k q n)))} ⊆
          {h : Fin (phaseStartStep ℓ k (q + 1) n) → Fin n × Fin n |
            PhaseStateOK ℓ k (q + 1) n (phaseStartStep ℓ k (q + 1) n) h} := by
        intro h hh
        have happ : Fin.append (h ∘ Fin.castAdd (phaseNq ℓ k q n))
            (h ∘ Fin.natAdd (phaseStartStep ℓ k q n)) = h := by
          funext i
          exact Fin.addCases (fun a ↦ Fin.append_left _ _ a) (fun b ↦ Fin.append_right _ _ b) i
        rw [← happ]
        exact hh.2
      have hle_split :
          ((greedyMinDegStrategy n k).historyPMF
              (phaseStartStep ℓ k q n + phaseNq ℓ k q n)).toMeasure.real
            {h | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n)
                (h ∘ Fin.castAdd (phaseNq ℓ k q n)) ∧
              PhaseStateOK ℓ k (q + 1) n (phaseStartStep ℓ k (q + 1) n)
                (Fin.append (h ∘ Fin.castAdd (phaseNq ℓ k q n))
                  (h ∘ Fin.natAdd (phaseStartStep ℓ k q n)))} ≤
          ((greedyMinDegStrategy n k).historyPMF
              (phaseStartStep ℓ k (q + 1) n)).toMeasure.real
            {h | PhaseStateOK ℓ k (q + 1) n (phaseStartStep ℓ k (q + 1) n) h} :=
        measureReal_mono hsub (measure_ne_top _ _)
      have hsum_ge :
          (1 - phaseErr ℓ k q n) *
            ((greedyMinDegStrategy n k).historyPMF (phaseStartStep ℓ k q n)).toMeasure.real
              {hist₀ | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀} ≤
          ∑ hist₀ : Fin (phaseStartStep ℓ k q n) → Fin n × Fin n,
            if PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀ then
              ((greedyMinDegStrategy n k).historyPMF (phaseStartStep ℓ k q n) hist₀).toReal *
                (((greedyMinDegStrategy n k).afterHist (phaseStartStep ℓ k q n) hist₀).historyPMF
                  (phaseNq ℓ k q n)).toMeasure.real
                    {h₁ | PhaseStateOK ℓ k (q + 1) n (phaseStartStep ℓ k (q + 1) n)
                      (Fin.append hist₀ h₁)} else 0 := by
        have hsum_reach : ((greedyMinDegStrategy n k).historyPMF
            (phaseStartStep ℓ k q n)).toMeasure.real
              {hist₀ | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀} =
            ∑ hist₀ : Fin (phaseStartStep ℓ k q n) → Fin n × Fin n,
              if PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀ then
                ((greedyMinDegStrategy n k).historyPMF (phaseStartStep ℓ k q n) hist₀).toReal
              else 0 := by
          rw [Measure.real_def, PMF.toMeasure_apply_fintype,
            ENNReal.toReal_sum fun a _ ↦ by
              by_cases ha : a ∈ {hist₀ | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀} <;>
                simp [ha, PMF.apply_ne_top]]
          refine Finset.sum_congr rfl fun a _ ↦ by
            by_cases ha : PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) a <;> simp [ha]
        rw [hsum_reach, Finset.mul_sum]
        refine Finset.sum_le_sum fun hist₀ _ ↦ ?_
        by_cases hok : PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀
        · simp only [hok, ↓reduceIte]
          have htr := (single_phase_transfer hk (by omega : q < ℓ) hn1 hn2 hn3 hn4 hn5 hist₀
            hok).2
          rw [mul_comm (1 - phaseErr ℓ k q n)]
          exact mul_le_mul_of_nonneg_left htr ENNReal.toReal_nonneg
        · simp [hok]
      exact hsum_ge.trans (hsplit.symm.trans_le hle_split)
    · filter_upwards [eventually_gt_atTop 0] with n hn0
      simp only [phaseReachProb, hn0, ↓reduceDIte]
      exact measureReal_le_one

private lemma semiRandomTau_minDegreeProp_le {ℓ k : ℕ} (_hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    semiRandomTau (minDegreeProp ℓ) k ≤ ENNReal.ofReal (minDegThreshold ℓ k) := by
  let _ : NeZero k := ⟨by omega⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have htend_step : Tendsto (fun n : ℕ ↦ (phaseStartStep ℓ k ℓ n : ℝ) / n) atTop
      (nhds (minDegThreshold ℓ k)) := by
    rw [← minDegPhaseStart_self ℓ k]
    exact tendsto_phaseStartStep_div hk le_rfl
  have ht : ∀ᶠ n : ℕ in atTop,
      (phaseStartStep ℓ k ℓ n : ℝ) ≤ (minDegThreshold ℓ k + (ε : ℝ)) * n := by
    filter_upwards [eventually_gt_atTop 0,
      htend_step.eventually (gt_mem_nhds (by linarith : minDegThreshold ℓ k <
        minDegThreshold ℓ k + (ε : ℝ)))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_lt_iff₀ hn_pos] at hlt
    exact hlt.le
  have haas : Tendsto
      (fun n : ℕ ↦ if h : 0 < n then
        let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
        (greedyMinDegStrategy n k).probGraph (minDegreeProp ℓ) (phaseStartStep ℓ k ℓ n) else 0)
      atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_phaseReachProb hk (le_rfl : ℓ ≤ ℓ))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [phaseReachProb, hn, ↓reduceDIte]
      let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      rw [SemiRandomStrategy.probGraph_def]
      exact measureReal_mono (fun hist hok ↦ hok.1) (measure_ne_top _ _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [hn, ↓reduceDIte]
      let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      exact SemiRandomStrategy.probGraph_le_one _ _ _
  have hle := semiRandomTau_le_of_aas (isMonotoneGraphProp_minDegreeProp ℓ)
    (fun n _ ↦ greedyMinDegStrategy n k) (phaseStartStep ℓ k ℓ) ht haas
  have hofReal : ENNReal.ofReal (minDegThreshold ℓ k + (ε : ℝ)) =
      ENNReal.ofReal (minDegThreshold ℓ k) + (ε : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add (minDegThreshold_nonneg ℓ k hk) hε_pos.le, ENNReal.ofReal_coe_nnreal]
  exact hle.trans_eq hofReal

private lemma le_semiRandomTau_minDegreeProp_threshold {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    ENNReal.ofReal (minDegThreshold ℓ k) ≤ semiRandomTau (minDegreeProp ℓ) k := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  set q := ℓ - 1
  have hq : q < ℓ := by omega
  have hq1 : q + 1 = ℓ := by omega
  let t_low : ℕ → ℕ := fun n ↦ phaseStartStep ℓ k q n + phaseS0 ℓ k q n
  have ht_low_tendsto : Tendsto (fun n : ℕ ↦ (t_low n : ℝ) / n) atTop
      (nhds (minDegThreshold ℓ k)) := by
    have hsum := (tendsto_phaseStartStep_div (ℓ := ℓ) hk hq.le).add (tendsto_phaseS0_div hk hq)
    rw [← minDegPhaseStart_succ, hq1, minDegPhaseStart_self] at hsum
    refine hsum.congr fun n ↦ ?_
    simp only [t_low, Nat.cast_add, add_div]
  have hprob_zero : Tendsto (fun n : ℕ ↦ if h : 0 < n then
      let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
      (greedyMinDegStrategy n k).probGraph (minDegreeProp ℓ) (t_low n) else 0)
      atTop (nhds 0) := by
    have hnot_one : Tendsto (fun n : ℕ ↦ if h : 0 < n then
        let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
        ((greedyMinDegStrategy n k).historyPMF (t_low n)).toMeasure.real
          {h | ¬ minDegreeProp ℓ (semiRandomGraphOfHist h)} else 0)
        atTop (nhds 1) := by
      have hprod : Tendsto (fun n ↦ (1 - phaseErr ℓ k q n) * phaseReachProb ℓ k hk q n)
          atTop (nhds 1) := by
        simpa using (tendsto_const_nhds.sub (tendsto_phaseErr ℓ k q)).mul
          (tendsto_phaseReachProb hk hq.le)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_phaseLargeN (ℓ := ℓ) hk hq, eventually_gt_atTop 0] with
          n ⟨hn1, hn2, hn3, hn4, hn5⟩ hn0
        let _ : NeZero n := ⟨Nat.ne_of_gt hn0⟩
        simp only [hn0, ↓reduceDIte, phaseReachProb]
        have hsplit := historyPMF_measureReal_prefix_split (greedyMinDegStrategy n k)
          (phaseStartStep ℓ k q n) (phaseS0 ℓ k q n)
          (fun hist₀ ↦ PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀)
          (fun hist₀ hist₁ ↦ ¬ minDegreeProp ℓ (semiRandomGraphOfHist (Fin.append hist₀ hist₁)))
        have hsub : {h : Fin (t_low n) → Fin n × Fin n |
            PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) (h ∘ Fin.castAdd (phaseS0 ℓ k q n)) ∧
            ¬ minDegreeProp ℓ (semiRandomGraphOfHist
              (Fin.append (h ∘ Fin.castAdd (phaseS0 ℓ k q n))
                (h ∘ Fin.natAdd (phaseStartStep ℓ k q n))))} ⊆
            {h : Fin (t_low n) → Fin n × Fin n |
              ¬ minDegreeProp ℓ (semiRandomGraphOfHist h)} := by
          intro h hh
          have happ : Fin.append (h ∘ Fin.castAdd (phaseS0 ℓ k q n))
              (h ∘ Fin.natAdd (phaseStartStep ℓ k q n)) = h := by
            funext i
            exact Fin.addCases (fun a ↦ Fin.append_left _ _ a) (fun b ↦ Fin.append_right _ _ b) i
          rw [← happ]
          exact hh.2
        have hle_split := measureReal_mono hsub
          (measure_ne_top ((greedyMinDegStrategy n k).historyPMF (t_low n)).toMeasure _)
        have hsum_ge :
            (1 - phaseErr ℓ k q n) *
              ((greedyMinDegStrategy n k).historyPMF (phaseStartStep ℓ k q n)).toMeasure.real
                {hist₀ | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀} ≤
            ∑ hist₀ : Fin (phaseStartStep ℓ k q n) → Fin n × Fin n,
              if PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀ then
                ((greedyMinDegStrategy n k).historyPMF (phaseStartStep ℓ k q n) hist₀).toReal *
                  (((greedyMinDegStrategy n k).afterHist
                      (phaseStartStep ℓ k q n) hist₀).historyPMF
                    (phaseS0 ℓ k q n)).toMeasure.real
                      {h₁ | ¬ minDegreeProp ℓ (semiRandomGraphOfHist (Fin.append hist₀ h₁))}
              else 0 := by
          have hsum_reach : ((greedyMinDegStrategy n k).historyPMF
              (phaseStartStep ℓ k q n)).toMeasure.real
                {hist₀ | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀} =
              ∑ hist₀ : Fin (phaseStartStep ℓ k q n) → Fin n × Fin n,
                if PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀ then
                  ((greedyMinDegStrategy n k).historyPMF (phaseStartStep ℓ k q n) hist₀).toReal
                else 0 := by
            rw [Measure.real_def, PMF.toMeasure_apply_fintype,
              ENNReal.toReal_sum fun a _ ↦ by
                by_cases ha :
                    a ∈ {hist₀ | PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀} <;>
                  simp [ha, PMF.apply_ne_top]]
            refine Finset.sum_congr rfl fun a _ ↦ by
              by_cases ha : PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) a <;> simp [ha]
          rw [hsum_reach, Finset.mul_sum]
          refine Finset.sum_le_sum fun hist₀ _ ↦ ?_
          by_cases hok : PhaseStateOK ℓ k q n (phaseStartStep ℓ k q n) hist₀
          · simp only [hok, ↓reduceIte]
            have htr := (single_phase_transfer hk hq hn1 hn2 hn3 hn4 hn5 hist₀ hok).1
            rw [hq1] at htr
            rw [mul_comm (1 - phaseErr ℓ k q n)]
            exact mul_le_mul_of_nonneg_left htr ENNReal.toReal_nonneg
          · simp [hok]
        exact hsum_ge.trans (hsplit.symm.trans_le hle_split)
      · filter_upwards [eventually_gt_atTop 0] with n hn0
        simp only [hn0, ↓reduceDIte]
        exact measureReal_le_one
    have hsub1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - if h : 0 < n then
        let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
        ((greedyMinDegStrategy n k).historyPMF (t_low n)).toMeasure.real
          {h | ¬ minDegreeProp ℓ (semiRandomGraphOfHist h)} else 0)
        atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot_one
    refine hsub1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [hn, ↓reduceDIte]
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    rw [SemiRandomStrategy.probGraph_def]
    have hcompl : {h : Fin (t_low n) → Fin n × Fin n |
        ¬ minDegreeProp ℓ (semiRandomGraphOfHist h)} =
        {h : Fin (t_low n) → Fin n × Fin n |
          minDegreeProp ℓ (semiRandomGraphOfHist h)}ᶜ := rfl
    have huniv :
        ((greedyMinDegStrategy n k).historyPMF (t_low n)).toMeasure.real Set.univ = 1 := by
      rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [hcompl, measureReal_compl MeasurableSet.of_discrete, huniv]
    ring
  have hdelta : ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal (minDegThreshold ℓ k - δ) ≤ semiRandomTau (minDegreeProp ℓ) k := by
    intro δ hδ
    let c := max 0 (minDegThreshold ℓ k - δ)
    let tδ : ℕ → ℕ := fun n ↦ ⌊c * n⌋₊
    have ht_le : ∀ᶠ n : ℕ in atTop, tδ n ≤ t_low n := by
      rcases le_or_gt (minDegThreshold ℓ k) δ with hle | hlt
      · have hc0 : c = 0 := max_eq_left (by linarith)
        exact Eventually.of_forall fun n ↦ by simp [tδ, hc0]
      · have hc_lt : c < minDegThreshold ℓ k := by
          dsimp [c]; rw [max_eq_right (by linarith)]; linarith
        filter_upwards [eventually_gt_atTop 0, ht_low_tendsto.eventually (lt_mem_nhds hc_lt)] with
          n hn hgt
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [lt_div_iff₀ hn_pos] at hgt
        exact Nat.floor_le_of_le hgt.le
    have hlt_half : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : SemiRandomStrategy n k),
        S.probGraph (minDegreeProp ℓ) (tδ n) < 1 / 2 := by
      filter_upwards [eventually_gt_atTop 0, ht_le,
        hprob_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        n hn htle hprob _ S
      simp only [hn, ↓reduceDIte] at hprob
      have hdom := (SemiRandomStrategy.dominates_iff_probGraph_le
        (isMonotoneGraphProp_minDegreeProp ℓ) (greedyMinDegStrategy n k) S).mp
        (greedyMinDegStrategy_dominates ℓ S) (tδ n)
      have hmono := (isMonotoneGraphProp_minDegreeProp ℓ).probGraph_mono
        (greedyMinDegStrategy n k) htle
      have heq_inst : (⟨Nat.ne_of_gt hn⟩ : NeZero n) = ‹NeZero n› := Subsingleton.elim _ _
      rw [heq_inst] at hprob
      exact hdom.trans_lt (hmono.trans_lt hprob)
    have hlim_le := le_semiRandomTau_of_eventually_lt (isMonotoneGraphProp_minDegreeProp ℓ)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hlt_half
    have hc_nn : 0 ≤ c := le_max_left _ _
    have htδ_tend : Tendsto (fun n : ℕ ↦ (tδ n : ℝ≥0∞) / (n : ℝ≥0∞)) atTop
        (nhds (ENNReal.ofReal c)) := by
      have hreal : Tendsto (fun n : ℕ ↦ ((tδ n : ℕ) : ℝ) / n) atTop (nhds c) :=
        tendsto_natFloor_mul_div hc_nn tendsto_const_nhds (Eventually.of_forall fun _ ↦ hc_nn)
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Function.comp_apply]
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rw [htδ_tend.limsup_eq] at hlim_le
    exact (ENNReal.ofReal_le_ofReal (le_max_right 0 (minDegThreshold ℓ k - δ))).trans hlim_le
  have htend_δ : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (minDegThreshold ℓ k - δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (minDegThreshold ℓ k))) := by
    have hcont : Continuous (fun δ : ℝ ↦ ENNReal.ofReal (minDegThreshold ℓ k - δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    simpa only [sub_zero] using
      ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  exact le_of_tendsto htend_δ (eventually_mem_nhdsWithin.mono fun δ hδ ↦ hdelta δ hδ)

/-- **Theorem 3.2**: for every `ℓ : ℕ` and `k ≥ 1`, the asymptotic semi-random threshold for
minimum degree at least `ℓ` equals `ENNReal.ofReal (minDegThreshold ℓ k)`. -/
theorem semiRandomTau_minDegreeProp_eq (ℓ k : ℕ) (hk : 1 ≤ k) :
    semiRandomTau (minDegreeProp ℓ) k = ENNReal.ofReal (minDegThreshold ℓ k) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [semiRandomTau_minDegreeProp_zero k hk, minDegThreshold_zero, ENNReal.ofReal_zero]
  · exact le_antisymm (semiRandomTau_minDegreeProp_le hℓ hk)
      (le_semiRandomTau_minDegreeProp_threshold hℓ hk)

/-- Deterministic edge-density lower bound `ℓ / 2 ≤ minDegThreshold ℓ k` for all `ℓ : ℕ` and
`k ≥ 1`. -/
theorem minDegThreshold_ge (ℓ k : ℕ) (hk : 1 ≤ k) :
    (ℓ : ℝ) / 2 ≤ minDegThreshold ℓ k := by
  have hle := le_semiRandomTau_minDegreeProp ℓ k
  rw [semiRandomTau_minDegreeProp_eq ℓ k hk] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (minDegThreshold_nonneg ℓ k hk)).mp hle

end MainTheorem

end Papers.arxiv_2302_13330

