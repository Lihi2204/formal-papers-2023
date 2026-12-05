module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilberto Berardinelli, Ramoni Adeogun, "On
   the required radio resources for ultra-reliable communication in highly interfered
   scenarios", arXiv:2306.06393 (v1), https://arxiv.org/abs/2306.06393, DOI:
   https://doi.org/10.1109/LCOMM.2023.3265265. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Probability.Distributions.Binomial

/-!
# Frequency-Hopped Resource Grid and Collision-Disruptive Dimensioning

This module formalizes Section II ("Setting up the scene") and Equations (1)–(2) of Section III
("Resource dimensioning with collisions as disruptive events") of Gilberto Berardinelli and
Ramoni Adeogun, *On the required radio resources for ultra-reliable communication in highly
interfered scenarios* (`arXiv:2306.06393v1`).

## Main declarations

* `Papers.«arxiv-2306.06393».resourceGridUnits`: number of resource units $N_{\mathrm{RU}} = p q$
  in a frame grid with $p$ frequency channels and $q$ time slots.
* `Papers.«arxiv-2306.06393».IsHoppingPattern`: predicate characterizing a valid $n$-repetition
  time-frequency hopping pattern on $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$ with distinct time
  slots and distinct frequency channels.
* `Papers.«arxiv-2306.06393».fig2BluePattern`, `Papers.«arxiv-2306.06393».fig2YellowPattern`:
  the concrete non-interfering $n = 3$ transmission patterns on a $p = 8, q = 5$ grid
  ($N_{\mathrm{RU}} = 40$) depicted in Figure 2.
* `Papers.«arxiv-2306.06393».singleNoCollisionProb`,
  `Papers.«arxiv-2306.06393».card_sdiff_hoppingPattern_div`,
  `Papers.«arxiv-2306.06393».noCollisionProb0`,
  `Papers.«arxiv-2306.06393».noCollisionProb0_eq_binomial_real_zero`,
  `Papers.«arxiv-2306.06393».failureProb0`, `Papers.«arxiv-2306.06393».failureProb0Real`:
  per-repetition no-collision probability $P_0$ (connected to the finite grid complement ratio and
  Mathlib's canonical `ProbabilityTheory.binomial`) and packet transmission failure probability
  $P_{f,0}$ without collision resolution.
* `Papers.«arxiv-2306.06393».continuousRequiredRU0`, `Papers.«arxiv-2306.06393».requiredRU0`:
  exact continuous and integer ceiling expressions for the required resource units $N_{\mathrm{RU}}$
  achieving target failure probability $P_f^{(\mathrm{T})}$.

## Source correspondence

* Section II resource grid $N_{\mathrm{RU}} = p q$ and time/frequency splits
  $p = N_{\mathrm{RU}}/q$, $q = N_{\mathrm{RU}}/p$ (`main.tex:76, 126`) -> `resourceGridUnits`,
  `card_resourceGrid`, `resourceGrid_freq_split`, `resourceGrid_time_split`
* Section II time-frequency hopping constraint $1 \le n \le \min(p, q)$ (`main.tex:76`) ->
  `IsHoppingPattern`, `IsHoppingPattern.le_min`, `IsHoppingPattern.bounds`,
  `exists_isHoppingPattern_iff`
* Figure 2 (`\label{fig2}`, `main.tex:78, 116-121`, `figure1.eps.png`) -> `fig2BluePattern`,
  `fig2YellowPattern`, `isHoppingPattern_fig2BluePattern`, `isHoppingPattern_fig2YellowPattern`,
  `disjoint_fig2BluePattern_fig2YellowPattern`
* Section III no-collision probability $P_0 = ((p q - n) / (p q))^d$ (`main.tex:89-90`) ->
  `singleNoCollisionProb`, `card_sdiff_hoppingPattern_div`, `noCollisionProb0`,
  `noCollisionProb0Real`, `noCollisionProb0_eq_binomial_real_zero`
* Equation (1) (`\label{eq:failure0}`, `main.tex:94-97`) -> `failureProb0`, `failureProb0Real`,
  `failureProb0_eq`
* Equation (2) (`\label{eq:nru}`, `main.tex:102-105`) -> `continuousRequiredRU0`, `requiredRU0`,
  `failureProb0Real_eq_iff_eq_continuousRequiredRU0`,
  `failureProb0Real_le_iff_continuousRequiredRU0_le`, `failureProb0Real_requiredRU0_le`
-/

public section

namespace Papers.arxiv_2306_06393

open Filter Set
open scoped Topology unitInterval

/-! ### Section II: Frame Resource Grid and Frequency-Time Hopping Patterns -/

/-- Total number of resource units $N_{\mathrm{RU}} = p q$ in a frame resource grid with $p$
frequency channels and $q$ time slots. -/
def resourceGridUnits (p q : ℕ) : ℕ := p * q

theorem resourceGridUnits_def (p q : ℕ) : resourceGridUnits p q = p * q := by rfl

/-- The cardinality of the frame resource grid $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$ equals
$N_{\mathrm{RU}} = p q$. -/
theorem card_resourceGrid (p q : ℕ) :
    Fintype.card (Fin p × Fin q) = resourceGridUnits p q := by
  simp [resourceGridUnits]

/-- Engineering the frequency dimension from total resource units and time slots gives
$p = N_{\mathrm{RU}} / q$ when $q > 0$. -/
theorem resourceGrid_freq_split {p q : ℕ} (hq : 0 < q) :
    resourceGridUnits p q / q = p :=
  Nat.mul_div_left p hq

/-- Engineering the time-slot dimension from total resource units and frequency channels gives
$q = N_{\mathrm{RU}} / p$ when $p > 0$. -/
theorem resourceGrid_time_split {p q : ℕ} (hp : 0 < p) :
    resourceGridUnits p q / p = q :=
  Nat.mul_div_right q hp

/-- A subset $S \subseteq \mathrm{Fin}\,p \times \mathrm{Fin}\,q$ of resource units is a valid
$n$-repetition frequency-time hopping pattern if $|S| = n$ and distinct repetitions use distinct
frequency channels and distinct time slots. -/
def IsHoppingPattern (p q n : ℕ) (S : Finset (Fin p × Fin q)) : Prop :=
  S.card = n ∧
    Set.InjOn Prod.fst (S : Set (Fin p × Fin q)) ∧
    Set.InjOn Prod.snd (S : Set (Fin p × Fin q))

@[simp, grind =]
theorem isHoppingPattern_iff (p q n : ℕ) (S : Finset (Fin p × Fin q)) :
    IsHoppingPattern p q n S ↔
      S.card = n ∧
        Set.InjOn Prod.fst (S : Set (Fin p × Fin q)) ∧
        Set.InjOn Prod.snd (S : Set (Fin p × Fin q)) := by
  rfl

/-- Every valid $n$-repetition hopping pattern on $p$ frequency channels and $q$ time slots
satisfies $n \le \min(p, q)$. -/
theorem IsHoppingPattern.le_min {p q n : ℕ} {S : Finset (Fin p × Fin q)}
    (hS : IsHoppingPattern p q n S) : n ≤ min p q := by
  rcases hS with ⟨hcard, hfst, hsnd⟩
  rw [le_min_iff, ← hcard]
  constructor
  · calc
      S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hfst).symm
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := Fintype.card_fin p
  · calc
      S.card = (S.image Prod.snd).card := (Finset.card_image_of_injOn hsnd).symm
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = q := Fintype.card_fin q

/-- A nonempty $n$-repetition hopping pattern on $p$ frequency channels and $q$ time slots
satisfies $1 \le n \le \min(p, q)$. -/
theorem IsHoppingPattern.bounds {p q n : ℕ} {S : Finset (Fin p × Fin q)}
    (hS : IsHoppingPattern p q n S) (hne : S.Nonempty) :
    1 ≤ n ∧ n ≤ min p q := by
  refine ⟨?_, hS.le_min⟩
  rw [← hS.1]
  exact Finset.Nonempty.card_pos hne

/-- Canonical diagonal $n$-repetition hopping pattern on $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$
when $n \le \min(p, q)$. -/
def diagonalHoppingPattern (p q n : ℕ) (hn : n ≤ min p q) : Finset (Fin p × Fin q) :=
  (Finset.univ : Finset (Fin n)).map
    ⟨fun i ↦
      (⟨i.1, lt_of_lt_of_le i.2 (le_trans hn (min_le_left p q))⟩,
       ⟨i.1, lt_of_lt_of_le i.2 (le_trans hn (min_le_right p q))⟩),
     by
       intro i j hij
       ext
       exact congrArg (fun x : Fin p × Fin q ↦ x.1.1) hij⟩

/-- The diagonal hopping pattern is a valid $n$-repetition frequency-time hopping pattern. -/
theorem isHoppingPattern_diagonalHoppingPattern (p q n : ℕ) (hn : n ≤ min p q) :
    IsHoppingPattern p q n (diagonalHoppingPattern p q n hn) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [diagonalHoppingPattern]
  · intro x hx y hy hxy
    simp only [diagonalHoppingPattern, Finset.coe_map, Set.mem_image,
      Finset.mem_coe, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij : i.1 = j.1 := congrArg (fun a : Fin p ↦ a.1) hxy
    ext <;> exact hij
  · intro x hx y hy hxy
    simp only [diagonalHoppingPattern, Finset.coe_map, Set.mem_image,
      Finset.mem_coe, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij : i.1 = j.1 := congrArg (fun b : Fin q ↦ b.1) hxy
    ext <;> exact hij

/-- A valid $n$-repetition frequency-time hopping pattern on
$\mathrm{Fin}\,p \times \mathrm{Fin}\,q$ exists if and only if $n \le \min(p, q)$. -/
theorem exists_isHoppingPattern_iff (p q n : ℕ) :
    (∃ S : Finset (Fin p × Fin q), IsHoppingPattern p q n S) ↔ n ≤ min p q :=
  ⟨fun ⟨_, hS⟩ ↦ hS.le_min, fun hn ↦ ⟨diagonalHoppingPattern p q n hn,
    isHoppingPattern_diagonalHoppingPattern p q n hn⟩⟩

/-- Concrete blue-device transmission pattern from Figure 2 on an $8 \times 5$ resource grid
($p = 8$ frequency channels, $q = 5$ time slots, $N_{\mathrm{RU}} = 40$, $n = 3$ repetitions). -/
def fig2BluePattern : Finset (Fin 8 × Fin 5) :=
  {(2, 0), (5, 2), (3, 3)}

/-- Concrete yellow-device transmission pattern from Figure 2 on an $8 \times 5$ resource grid
($p = 8$ frequency channels, $q = 5$ time slots, $N_{\mathrm{RU}} = 40$, $n = 3$ repetitions). -/
def fig2YellowPattern : Finset (Fin 8 × Fin 5) :=
  {(4, 1), (5, 3), (1, 4)}

theorem fig2BluePattern_def : fig2BluePattern = {(2, 0), (5, 2), (3, 3)} := by rfl

theorem fig2YellowPattern_def : fig2YellowPattern = {(4, 1), (5, 3), (1, 4)} := by rfl

/-- The blue-device pattern in Figure 2 is a valid $3$-repetition hopping pattern on the
$8 \times 5$ resource grid. -/
theorem isHoppingPattern_fig2BluePattern :
    IsHoppingPattern 8 5 3 fig2BluePattern := by
  rw [fig2BluePattern_def]
  exact ⟨by decide, Finset.injOn_of_card_image_eq (by decide),
    Finset.injOn_of_card_image_eq (by decide)⟩

/-- The yellow-device pattern in Figure 2 is a valid $3$-repetition hopping pattern on the
$8 \times 5$ resource grid. -/
theorem isHoppingPattern_fig2YellowPattern :
    IsHoppingPattern 8 5 3 fig2YellowPattern := by
  rw [fig2YellowPattern_def]
  exact ⟨by decide, Finset.injOn_of_card_image_eq (by decide),
    Finset.injOn_of_card_image_eq (by decide)⟩

/-- The two transmission patterns in Figure 2 are non-interfering (disjoint on the $40$-unit
resource grid). -/
theorem disjoint_fig2BluePattern_fig2YellowPattern :
    Disjoint fig2BluePattern fig2YellowPattern := by
  rw [fig2BluePattern_def, fig2YellowPattern_def]
  decide

/-! ### Section III: Packet Erasure Model with Collisions as Disruptive Events -/

/-- Probability $\frac{N_{\mathrm{RU}} - n}{N_{\mathrm{RU}}}$ that a given packet repetition of the
target device does not collide with the $n$ repetitions of a single interfering device over
$N_{\mathrm{RU}}$ resource units. -/
noncomputable def singleNoCollisionProb (nru n : ℝ) : ℝ :=
  (nru - n) / nru

theorem singleNoCollisionProb_def (nru n : ℝ) :
    singleNoCollisionProb nru n = (nru - n) / nru := by rfl

@[simp, grind =]
theorem singleNoCollisionProb_eq_one_sub_div {nru : ℝ} (hnru : nru ≠ 0) (n : ℝ) :
    singleNoCollisionProb nru n = 1 - n / nru := by
  rw [singleNoCollisionProb, sub_div, div_self hnru]

/-- On a resource grid of $p$ frequency channels and $q$ time slots, the single-interferer
no-collision probability is $\frac{p q - n}{p q}$. -/
theorem singleNoCollisionProb_grid (p q n : ℝ) :
    singleNoCollisionProb (p * q) n = (p * q - n) / (p * q) := by rfl

/-- On a $p \times q$ resource grid, the fraction of resource units avoiding an interfering device's
valid $n$-repetition hopping pattern $S$ equals $\frac{p q - n}{p q}$. -/
theorem card_sdiff_hoppingPattern_div {p q n : ℕ}
    {S : Finset (Fin p × Fin q)} (hS : IsHoppingPattern p q n S) :
    ((Finset.univ \ S).card : ℝ) / (Fintype.card (Fin p × Fin q) : ℝ) =
      singleNoCollisionProb (resourceGridUnits p q : ℝ) n := by
  have hle : n ≤ p * q := by
    calc
      n = S.card := hS.1.symm
      _ ≤ (Finset.univ : Finset (Fin p × Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p * q := by simp
  have hcard : (Finset.univ \ S).card = p * q - n := by
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, hS.1]
  rw [hcard, card_resourceGrid, resourceGridUnits_def, singleNoCollisionProb_def,
    Nat.cast_sub hle]

/-- Probability $P_0 = \left(\frac{N_{\mathrm{RU}} - n}{N_{\mathrm{RU}}}\right)^d$ of having no
collision at a given packet repetition with any of the $d$ independent interfering devices. -/
noncomputable def noCollisionProb0 (nru n : ℝ) (d : ℕ) : ℝ :=
  ((nru - n) / nru) ^ d

theorem noCollisionProb0_def (nru n : ℝ) (d : ℕ) :
    noCollisionProb0 nru n d = ((nru - n) / nru) ^ d := by rfl

/-- Real-exponent form $P_0 = \left(1 - \frac{n}{N_{\mathrm{RU}}}\right)^d$ of the per-repetition
no-collision probability. -/
noncomputable def noCollisionProb0Real (nru n d : ℝ) : ℝ :=
  (1 - n / nru) ^ d

theorem noCollisionProb0Real_def (nru n d : ℝ) :
    noCollisionProb0Real nru n d = (1 - n / nru) ^ d := by rfl

theorem noCollisionProb0_eq_one_sub_div_pow {nru : ℝ} (hnru : nru ≠ 0) (n : ℝ) (d : ℕ) :
    noCollisionProb0 nru n d = (1 - n / nru) ^ d := by
  rw [noCollisionProb0, sub_div, div_self hnru]

theorem noCollisionProb0_eq_noCollisionProb0Real {nru : ℝ} (hnru : nru ≠ 0) (n : ℝ) (d : ℕ) :
    noCollisionProb0 nru n d = noCollisionProb0Real nru n d := by
  rw [noCollisionProb0_eq_one_sub_div_pow hnru, noCollisionProb0Real, Real.rpow_natCast]

/-- The no-collision probability $P_0 = \left(1 - \frac{n}{N_{\mathrm{RU}}}\right)^d$ equals the
zero-collision probability of Mathlib's canonical binomial distribution
`ProbabilityTheory.binomial` with parameters $d$ and $p_{\mathrm{coll}} = n / N_{\mathrm{RU}}$. -/
theorem noCollisionProb0_eq_binomial_real_zero {nru n : ℝ}
    (hn0 : 0 ≤ n) (hnnru : n ≤ nru) (hnru : 0 < nru) (d : ℕ) :
    noCollisionProb0 nru n d =
      (ProbabilityTheory.binomial d
        ⟨n / nru, ⟨div_nonneg hn0 hnru.le, (div_le_one hnru).mpr hnnru⟩⟩).real {0} := by
  rw [noCollisionProb0_eq_one_sub_div_pow hnru.ne', ProbabilityTheory.binomial_real_zero]

/-- Transmission failure probability $P_{f,0} = (1 - P_0)^n$ in the packet erasure model without
collision resolution, for natural repetition count $n$ and interferer count $d$. -/
noncomputable def failureProb0 (nru : ℝ) (n d : ℕ) : ℝ :=
  (1 - noCollisionProb0 nru n d) ^ n

theorem failureProb0_def (nru : ℝ) (n d : ℕ) :
    failureProb0 nru n d = (1 - noCollisionProb0 nru n d) ^ n := by rfl

/-- Continuous-domain transmission failure probability
$P_{f,0} = \left(1 - \left(1 - \frac{n}{N_{\mathrm{RU}}}\right)^d\right)^n$ without collision
resolution. -/
noncomputable def failureProb0Real (nru n d : ℝ) : ℝ :=
  (1 - (1 - n / nru) ^ d) ^ n

theorem failureProb0Real_def (nru n d : ℝ) :
    failureProb0Real nru n d = (1 - (1 - n / nru) ^ d) ^ n := by rfl

/-- Closed-form expression $P_{f,0} = (1 - P_0)^n = (1 - (1 - n / N_{\mathrm{RU}})^d)^n$ for the
transmission failure probability without collision resolution. -/
theorem failureProb0_eq {nru : ℝ} (hnru : nru ≠ 0) (n d : ℕ) :
    failureProb0 nru n d = (1 - (1 - (n : ℝ) / nru) ^ d) ^ n := by
  rw [failureProb0, noCollisionProb0_eq_one_sub_div_pow hnru]

theorem failureProb0_eq_failureProb0Real {nru : ℝ} (hnru : nru ≠ 0) (n d : ℕ) :
    failureProb0 nru n d = failureProb0Real nru n d := by
  rw [failureProb0_eq hnru, failureProb0Real, Real.rpow_natCast, Real.rpow_natCast]

/-- Continuous required number of resource units
$f(n) = \frac{n}{1 - \left(1 - \left(P_f^{(\mathrm{T})}\right)^{1/n}\right)^{1/d}}$ for target
failure probability $P_f^{(\mathrm{T})}$ without collision resolution. -/
noncomputable def continuousRequiredRU0 (pf n d : ℝ) : ℝ :=
  n / (1 - (1 - pf ^ (1 / n)) ^ (1 / d))

theorem continuousRequiredRU0_def (pf n d : ℝ) :
    continuousRequiredRU0 pf n d = n / (1 - (1 - pf ^ (1 / n)) ^ (1 / d)) := by rfl

/-- Integer required number of resource units
$N_{\mathrm{RU}} = \lceil n / (1 - (1 - (P_f^{(\mathrm{T})})^{1/n})^{1/d}) \rceil$
for target failure probability $P_f^{(\mathrm{T})}$ without collision resolution. -/
noncomputable def requiredRU0 (pf n d : ℝ) : ℤ :=
  ⌈continuousRequiredRU0 pf n d⌉

theorem requiredRU0_def (pf n d : ℝ) :
    requiredRU0 pf n d = ⌈continuousRequiredRU0 pf n d⌉ := by rfl

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $n > 0$, the quantity
$y = \left(P_f^{(\mathrm{T})}\right)^{1/n}$ lies strictly inside $(0, 1)$. -/
theorem rpow_inv_mem_Ioo {pf n : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) :
    pf ^ (1 / n) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hpf0 _, Real.rpow_lt_one hpf0.le hpf1 (one_div_pos.mpr hn)⟩

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, $n > 0$, and $d > 0$, the denominator
$1 - \left(1 - \left(P_f^{(\mathrm{T})}\right)^{1/n}\right)^{1/d}$ lies strictly inside $(0, 1)$. -/
theorem denom_continuousRequiredRU0_mem_Ioo {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    1 - (1 - pf ^ (1 / n)) ^ (1 / d) ∈ Ioo (0 : ℝ) 1 := by
  have hy := rpow_inv_mem_Ioo hpf0 hpf1 hn
  have h1y0 : 0 < 1 - pf ^ (1 / n) := sub_pos.mpr hy.2
  have h1y1 : 1 - pf ^ (1 / n) < 1 := sub_lt_self 1 hy.1
  have hr0 : 0 < (1 - pf ^ (1 / n)) ^ (1 / d) := Real.rpow_pos_of_pos h1y0 _
  have hr1 : (1 - pf ^ (1 / n)) ^ (1 / d) < 1 :=
    Real.rpow_lt_one h1y0.le h1y1 (one_div_pos.mpr hd)
  exact ⟨sub_pos.mpr hr1, sub_lt_self 1 hr0⟩

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, $n > 0$, and $d > 0$, the continuous required resource unit
count satisfies $f(n) > n$. -/
theorem lt_continuousRequiredRU0 {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    n < continuousRequiredRU0 pf n d := by
  have hden := denom_continuousRequiredRU0_mem_Ioo hpf0 hpf1 hn hd
  rw [continuousRequiredRU0, lt_div_iff₀ hden.1]
  nlinarith [hden.2]

/-- Evaluating $P_{f,0}$ at the continuous required resource value `continuousRequiredRU0 pf n d`
recovers the target failure probability $P_f^{(\mathrm{T})}$. -/
theorem failureProb0Real_continuousRequiredRU0 {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    failureProb0Real (continuousRequiredRU0 pf n d) n d = pf := by
  have hy := rpow_inv_mem_Ioo hpf0 hpf1 hn
  have h1y0 : 0 ≤ 1 - pf ^ (1 / n) := (sub_pos.mpr hy.2).le
  have hdiv : n / continuousRequiredRU0 pf n d = 1 - (1 - pf ^ (1 / n)) ^ (1 / d) := by
    rw [continuousRequiredRU0, div_div_cancel₀ hn.ne']
  rw [failureProb0Real, hdiv, sub_sub_cancel, ← Real.rpow_mul h1y0,
    one_div_mul_cancel hd.ne', Real.rpow_one, sub_sub_cancel, ← Real.rpow_mul hpf0.le,
    one_div_mul_cancel hn.ne', Real.rpow_one]

/-- The failure probability $P_{f,0}(N_{\mathrm{RU}}, n, d)$ is strictly decreasing in
$N_{\mathrm{RU}}$ on $(n, \infty)$ for $n > 0$ and $d > 0$. -/
theorem strictAntiOn_failureProb0Real {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    StrictAntiOn (fun nru ↦ failureProb0Real nru n d) (Ioi n) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  have hx0 : 0 < x := lt_trans hn hx
  have hy0 : 0 < y := lt_trans hn hy
  have hdiv : n / y < n / x := div_lt_div_of_pos_left hn hx0 hxy
  have hsub : 1 - n / x < 1 - n / y := sub_lt_sub_left hdiv 1
  have h1x_pos : 0 < 1 - n / x := by
    rw [sub_pos, div_lt_one hx0]
    exact hx
  have h1y_lt : 1 - n / y < 1 := sub_lt_self 1 (div_pos hn hy0)
  have hpow1 : (1 - n / x) ^ d < (1 - n / y) ^ d :=
    Real.rpow_lt_rpow h1x_pos.le hsub hd
  have hpow1_lt : (1 - n / y) ^ d < 1 := Real.rpow_lt_one (lt_trans h1x_pos hsub).le h1y_lt hd
  have hsub2 : 1 - (1 - n / y) ^ d < 1 - (1 - n / x) ^ d := sub_lt_sub_left hpow1 1
  have h1y_pow_pos : 0 < 1 - (1 - n / y) ^ d := sub_pos.mpr hpow1_lt
  exact Real.rpow_lt_rpow h1y_pow_pos.le hsub2 hn

/-- Solving $P_{f,0} = P_f^{(\mathrm{T})}$ for $N_{\mathrm{RU}} > n$ yields the exact expression
$N_{\mathrm{RU}} = \frac{n}{1 - \left(1 - \left(P_f^{(\mathrm{T})}\right)^{1/n}\right)^{1/d}}$. -/
theorem failureProb0Real_eq_iff_eq_continuousRequiredRU0 {pf n d nru : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) (hnru : n < nru) :
    failureProb0Real nru n d = pf ↔ nru = continuousRequiredRU0 pf n d := by
  have hreq : n < continuousRequiredRU0 pf n d := lt_continuousRequiredRU0 hpf0 hpf1 hn hd
  have hanti := strictAntiOn_failureProb0Real hn hd
  constructor
  · intro h
    rw [← failureProb0Real_continuousRequiredRU0 hpf0 hpf1 hn hd] at h
    exact hanti.injOn hnru hreq h
  · rintro rfl
    exact failureProb0Real_continuousRequiredRU0 hpf0 hpf1 hn hd

/-- Achieving failure probability $P_{f,0} \le P_f^{(\mathrm{T})}$ for $N_{\mathrm{RU}} > n$ is
equivalent to
$N_{\mathrm{RU}} \ge \frac{n}{1 - \left(1 - \left(P_f^{(\mathrm{T})}\right)^{1/n}\right)^{1/d}}$. -/
theorem failureProb0Real_le_iff_continuousRequiredRU0_le {pf n d nru : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) (hnru : n < nru) :
    failureProb0Real nru n d ≤ pf ↔ continuousRequiredRU0 pf n d ≤ nru := by
  have hreq : n < continuousRequiredRU0 pf n d := lt_continuousRequiredRU0 hpf0 hpf1 hn hd
  have hanti := strictAntiOn_failureProb0Real hn hd
  have heq := failureProb0Real_continuousRequiredRU0 hpf0 hpf1 hn hd
  constructor
  · intro h
    rw [← heq] at h
    by_contra! hlt
    exact not_lt_of_ge h (hanti hnru hreq hlt)
  · intro h
    rw [← heq]
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (hanti hreq hnru hlt).le

/-- The integer ceiling formula `requiredRU0 pf n d` satisfies
$P_{f,0}(N_{\mathrm{RU}}, n, d) \le P_f^{(\mathrm{T})}$, and any smaller integer $N > n$ fails to
meet the target $P_f^{(\mathrm{T})}$. -/
theorem failureProb0Real_requiredRU0_le {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    failureProb0Real (requiredRU0 pf n d : ℝ) n d ≤ pf ∧
      ∀ N : ℤ, n < (N : ℝ) → N < requiredRU0 pf n d → pf < failureProb0Real (N : ℝ) n d := by
  have hreq : n < continuousRequiredRU0 pf n d := lt_continuousRequiredRU0 hpf0 hpf1 hn hd
  have hceil : continuousRequiredRU0 pf n d ≤ (requiredRU0 pf n d : ℝ) :=
    Int.le_ceil (continuousRequiredRU0 pf n d)
  refine ⟨(failureProb0Real_le_iff_continuousRequiredRU0_le hpf0 hpf1 hn hd
    (lt_of_lt_of_le hreq hceil)).mpr hceil, ?_⟩
  intro N hN hlt
  rw [requiredRU0, Int.lt_ceil] at hlt
  by_contra! hle
  have hge := (failureProb0Real_le_iff_continuousRequiredRU0_le hpf0 hpf1 hn hd hN).mp hle
  linarith

/-- For any $x > 0$, $\frac{x^h - 1}{h} \to \ln x$ as $h \to 0$ ($h \ne 0$). -/
theorem tendsto_rpow_sub_one_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun h : ℝ ↦ (x ^ h - 1) / h) (𝓝[≠] 0) (𝓝 (Real.log x)) := by
  have hd : HasDerivAt (fun h : ℝ ↦ x ^ h) (Real.log x) 0 := by
    simpa [Real.rpow_zero, one_mul] using (hasDerivAt_id (0 : ℝ)).const_rpow hx
  simpa [sub_zero, Real.rpow_zero, smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero

end Papers.arxiv_2306_06393
