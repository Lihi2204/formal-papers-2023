module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.Model
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Decoding the 3D Chamon Model: Noise, Syndrome, and Lemma 3 (`Sections 5.1–5.2`, `Appendix B`)

This module formalizes Sections 5.1–5.2 (up to Example 1) and Appendix B of Zhao, Wu, and Guo
(`arXiv:2303.05267v1`), covering the single-qubit depolarizing channel identity (`Eq. (13)`),
threshold error rate (`Definition 3`), stabilizer classes and syndrome parity invariant (`Lemma 2`),
the second-nearest-neighbor $Z$-chain operator (`Lemma 3` and repaired `Appendix B`), sharp
counterexamples for the missing $\alpha_y \ge 3$ and off-by-one chain-length conditions, and
`Example 1`. The four-step error elimination algorithm, global randomized properties, and Appendix C
probabilistic greedy local algorithm live in `Papers.arxiv_2303_05267.ErrorElimination`.
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma exMinus_eq_neg {αx αy αz : ℕ} :
    (exMinus : ChamonSite αx αy αz) = -exPlus := by
  rw [exMinus_def, exPlus_def]; ext <;> simp

private lemma eyMinus_eq_neg {αx αy αz : ℕ} :
    (eyMinus : ChamonSite αx αy αz) = -eyPlus := by
  rw [eyMinus_def, eyPlus_def]; ext <;> simp

private lemma ezMinus_eq_neg {αx αy αz : ℕ} :
    (ezMinus : ChamonSite αx αy αz) = -ezPlus := by
  rw [ezMinus_def, ezPlus_def]; ext <;> simp

private lemma ite_zmod2_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · simp only [hp, h.mp hp, ite_true]
  · simp only [hp, mt h.mpr hp, ite_false]

/-! ### 1. Noise model and threshold error rate (`Section 5.1`, `main.tex:590–616`) -/

/-- Single-qubit depolarizing channel $\mathcal{E}(\rho) = \frac{p'}{2} I + (1 - p') \rho$
(`Eq. (13)`, `main.tex:594–598`). -/
noncomputable def depolarizingChannel (p' : ℂ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (ZMod 2) (ZMod 2) ℂ :=
  (p' / 2) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) + (1 - p') • ρ

theorem depolarizingChannel_def (p' : ℂ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    depolarizingChannel p' ρ =
      (p' / 2) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) + (1 - p') • ρ := by rfl

/-- **Eq. (13) (`main.tex:594–598`)**: For any trace-one $2 \times 2$ matrix $\rho$ and
$p = 3 p' / 4$, the depolarizing channel admits the Pauli-Kraus representation
$\frac{p'}{2} I + (1 - p')\rho = (1 - p)\rho + \frac{p}{3}(X\rho X + Y\rho Y + Z\rho Z)$. -/
theorem depolarizingChannel_eq_kraus (p' : ℂ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ)
    (htr : ρ.trace = 1) :
    depolarizingChannel p' ρ =
      (1 - (3 * p' / 4)) • ρ +
        ((3 * p' / 4) / 3) •
          (pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ) := by
  have hsum : ∀ f : ZMod 2 → ℂ, (∑ k : ZMod 2, f k) = f 0 + f 1 := fun f => by
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hu, Finset.sum_pair (by decide)]
  have htr' : ρ 0 0 + ρ 1 1 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, hsum] using htr
  obtain ⟨hx00, hx01, hx10, hx11⟩ := pauliX_entries
  obtain ⟨hy00, hy01, hy10, hy11⟩ := pauliY_entries
  obtain ⟨hz00, hz01, hz10, hz11⟩ := pauliZ_entries
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  ext i j
  rw [depolarizingChannel_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, hsum,
    Matrix.one_apply]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp only [h01, h10, ite_true, ite_false, hx00, hx01, hx10, hx11,
      hy00, hy01, hy10, hy11, hz00, hz01, hz10, hz11] <;>
    (ring_nf; simp only [Complex.I_sq])
  · linear_combination -(p' / 2) * htr'
  · ring
  · ring
  · linear_combination -(p' / 2) * htr'

/-- Below-threshold condition of Definition 3 (`main.tex:612–615`): for every $\varepsilon > 0$,
there exists $d_0$ such that $|P_L(d, p)| < \varepsilon$ for all $d > d_0$ and $0 \le p < p'$. -/
def IsBelowThreshold (PL : ℕ → ℝ → ℝ) (p' : ℝ) : Prop :=
  ∀ ε > 0, ∃ d₀ : ℕ, ∀ d > d₀, ∀ p, 0 ≤ p → p < p' → |PL d p| < ε

/-- **Definition 3 (`main.tex:612–616`)**: threshold error rate
$p_{\mathrm{th}} = \sup \{p' \in [0, 1] \mid \mathrm{IsBelowThreshold}(P_L, p')\}$. -/
noncomputable def thresholdErrorRate (PL : ℕ → ℝ → ℝ) : ℝ :=
  sSup {p' : ℝ | 0 ≤ p' ∧ p' ≤ 1 ∧ IsBelowThreshold PL p'}

theorem IsBelowThreshold.mono {PL : ℕ → ℝ → ℝ} {p₁ p₂ : ℝ} (h : p₁ ≤ p₂)
    (hp₂ : IsBelowThreshold PL p₂) : IsBelowThreshold PL p₁ := by
  intro ε hε
  obtain ⟨d₀, hd₀⟩ := hp₂ ε hε
  exact ⟨d₀, fun d hd p hp0 hp1 => hd₀ d hd p hp0 (lt_of_lt_of_le hp1 h)⟩

theorem isBelowThreshold_zero (PL : ℕ → ℝ → ℝ) : IsBelowThreshold PL 0 := by
  intro ε _
  exact ⟨0, fun _ _ p hp0 hp => absurd (lt_of_le_of_lt hp0 hp) (lt_irrefl 0)⟩

theorem thresholdErrorRate_nonneg (PL : ℕ → ℝ → ℝ) : 0 ≤ thresholdErrorRate PL := by
  refine le_csSup ⟨1, fun x hx => hx.2.1⟩ ?_
  exact ⟨le_rfl, zero_le_one, isBelowThreshold_zero PL⟩

theorem thresholdErrorRate_le_one (PL : ℕ → ℝ → ℝ) : thresholdErrorRate PL ≤ 1 := by
  refine csSup_le ⟨0, le_rfl, zero_le_one, isBelowThreshold_zero PL⟩ ?_
  intro x hx
  exact hx.2.1

theorem le_thresholdErrorRate_of_zero {PL : ℕ → ℝ → ℝ} {p₀ : ℝ}
    (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (hzero : ∀ d p, 0 ≤ p → p < p₀ → PL d p = 0) :
    p₀ ≤ thresholdErrorRate PL := by
  refine le_csSup ⟨1, fun x hx => hx.2.1⟩ ⟨hp0, hp1, ?_⟩
  intro ε hε
  exact ⟨0, fun d _ p hp hlt => by rw [hzero d p hp hlt, abs_zero]; exact hε⟩

/-! ### 2. Syndrome map and Lemma 2 (`Section 5.2`, `main.tex:663–678`) -/

/-- The stabilizer syndrome of a Pauli error `(a, b)` at stabilizer site `s`:
equals `1` iff the error anticommutes with $S_s$. -/
def chamonSyndrome {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2) (s : ChamonStabSite αx αy αz) : ZMod 2 :=
  symplecticPairing (stabXVec s) (stabZVec s) a b

theorem chamonSyndrome_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a b : ChamonData αx αy αz → ZMod 2) (s : ChamonStabSite αx αy αz) :
    chamonSyndrome a b s = symplecticPairing (stabXVec s) (stabZVec s) a b := by rfl

@[simp] theorem chamonSyndrome_zero {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    chamonSyndrome (αx := αx) (αy := αy) (αz := αz) 0 0 = 0 := by
  funext s
  simp [chamonSyndrome, symplecticPairing_def]

theorem chamonSyndrome_add {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (a₁ b₁ a₂ b₂ : ChamonData αx αy αz → ZMod 2) :
    chamonSyndrome (a₁ + a₂) (b₁ + b₂) = chamonSyndrome a₁ b₁ + chamonSyndrome a₂ b₂ := by
  funext s
  simp only [chamonSyndrome, symplecticPairing_def, dotProduct_add, Pi.add_apply]
  ring

theorem chamonSyndrome_sum_left {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {ι : Type*} (S : Finset ι) (f : ι → ChamonData αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (∑ i ∈ S, f i) 0 s = ∑ i ∈ S, chamonSyndrome (f i) 0 s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chamonSyndrome_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have := congrFun (chamonSyndrome_add (f a) 0 (∑ i ∈ t, f i) 0) s
    simpa using this

theorem chamonSyndrome_sum_right {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {ι : Type*} (S : Finset ι) (g : ι → ChamonData αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome 0 (∑ i ∈ S, g i) s = ∑ i ∈ S, chamonSyndrome 0 (g i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chamonSyndrome_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have := congrFun (chamonSyndrome_add 0 (g a) 0 (∑ i ∈ t, g i)) s
    simpa using this

theorem chamonSyndrome_eq_zero_iff_mem_normalizer {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (a b : ChamonData αx αy αz → ZMod 2) :
    chamonSyndrome a b = 0 ↔
      pauliHermUnitary a b ∈ Subgroup.normalizer
        ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
          Set (Matrix.pauliGroup (ChamonData αx αy αz))) := by
  rw [mem_normalizer_chamon_iff, pauliSymplecticRepr_pauliHermUnitary]
  constructor
  · intro h s; exact congrFun h s
  · intro h; funext s; exact h s

private lemma site_eq_add_iff {αx αy αz : ℕ} (p q e : ChamonSite αx αy αz) :
    (p = q + e) ↔ (q = p + (-e)) := by
  constructor <;> intro h
  · calc q = (q + e) + (-e) := by abel
      _ = p + (-e) := by rw [← h]
  · calc p = (p + (-e)) + e := by abel
      _ = q + e := by rw [← h]

/-- Exact syndrome of a single-$Z$ error at data qubit `p` (with `siteParity p = 0`):
excites the four adjacent stabilizers $p \pm e_x, p \pm e_y$. -/
theorem chamonSyndrome_singleZ {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : ChamonSite αx αy αz) (hp : siteParity p = 0) (s : ChamonStabSite αx αy αz) :
    chamonSyndrome 0 (siteInd p) s =
      (if s.1 = p + exMinus then 1 else 0) + (if s.1 = p + exPlus then 1 else 0) +
      (if s.1 = p + eyMinus then 1 else 0) + (if s.1 = p + eyPlus then 1 else 0) := by
  rw [chamonSyndrome, symplecticPairing_def, dotProduct_zero, add_zero,
    dotProduct_siteInd _ _ hp, stabXVec_apply]
  simp only [siteInd_apply]
  have hx1 : (p = s.1 + exPlus) ↔ (s.1 = p + exMinus) := by
    rw [site_eq_add_iff, ← exMinus_eq_neg]
  have hx2 : (p = s.1 + exMinus) ↔ (s.1 = p + exPlus) := by
    rw [site_eq_add_iff, exMinus_eq_neg, neg_neg]
  have hy1 : (p = s.1 + eyPlus) ↔ (s.1 = p + eyMinus) := by
    rw [site_eq_add_iff, ← eyMinus_eq_neg]
  have hy2 : (p = s.1 + eyMinus) ↔ (s.1 = p + eyPlus) := by
    rw [site_eq_add_iff, eyMinus_eq_neg, neg_neg]
  rw [ite_zmod2_congr hx1, ite_zmod2_congr hx2, ite_zmod2_congr hy1, ite_zmod2_congr hy2]

/-- Exact syndrome of a single-$X$ error at data qubit `p` (with `siteParity p = 0`):
excites the four adjacent stabilizers $p \pm e_y, p \pm e_z$. -/
theorem chamonSyndrome_singleX {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : ChamonSite αx αy αz) (hp : siteParity p = 0) (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (siteInd p) 0 s =
      (if s.1 = p + eyMinus then 1 else 0) + (if s.1 = p + eyPlus then 1 else 0) +
      (if s.1 = p + ezMinus then 1 else 0) + (if s.1 = p + ezPlus then 1 else 0) := by
  rw [chamonSyndrome, symplecticPairing_def, dotProduct_zero, zero_add,
    dotProduct_siteInd _ _ hp, stabZVec_apply]
  simp only [siteInd_apply]
  have hy1 : (p = s.1 + eyPlus) ↔ (s.1 = p + eyMinus) := by
    rw [site_eq_add_iff, ← eyMinus_eq_neg]
  have hy2 : (p = s.1 + eyMinus) ↔ (s.1 = p + eyPlus) := by
    rw [site_eq_add_iff, eyMinus_eq_neg, neg_neg]
  have hz1 : (p = s.1 + ezPlus) ↔ (s.1 = p + ezMinus) := by
    rw [site_eq_add_iff, ← ezMinus_eq_neg]
  have hz2 : (p = s.1 + ezMinus) ↔ (s.1 = p + ezPlus) := by
    rw [site_eq_add_iff, ezMinus_eq_neg, neg_neg]
  rw [ite_zmod2_congr hy1, ite_zmod2_congr hy2, ite_zmod2_congr hz1, ite_zmod2_congr hz2]

/-- Exact syndrome of a single-$Y$ error at data qubit `p` (with `siteParity p = 0`):
excites the four adjacent stabilizers $p \pm e_x, p \pm e_z$. -/
theorem chamonSyndrome_singleY {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p : ChamonSite αx αy αz) (hp : siteParity p = 0) (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (siteInd p) (siteInd p) s =
      (if s.1 = p + exMinus then 1 else 0) + (if s.1 = p + exPlus then 1 else 0) +
      (if s.1 = p + ezMinus then 1 else 0) + (if s.1 = p + ezPlus then 1 else 0) := by
  have hadd := congrFun (chamonSyndrome_add (siteInd p) 0 0 (siteInd p)) s
  simp only [add_zero, zero_add, Pi.add_apply] at hadd
  rw [hadd, chamonSyndrome_singleX p hp s, chamonSyndrome_singleZ p hp s]
  ring_nf
  have h2' : (2 : ZMod 2) = 0 := by decide
  simp [h2']

/-- Coordinate-wise mod-2 reduction of a lattice site. -/
def siteMod2 {αx αy αz : ℕ} (p : ChamonSite αx αy αz) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (ZMod.castHom (dvd_mul_right 2 αx) (ZMod 2) p.1,
   ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2) p.2.1,
   ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) p.2.2)

theorem siteMod2_apply {αx αy αz : ℕ} (p : ChamonSite αx αy αz) :
    siteMod2 p =
      (ZMod.castHom (dvd_mul_right 2 αx) (ZMod 2) p.1,
       ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2) p.2.1,
       ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) p.2.2) := by rfl

/-- Representatives $s_0 = (0,1,0)$, $s_1 = (1,0,0)$, $s_2 = (0,0,1)$, $s_3 = (1,1,1)$ of the
four stabilizer classes (`Eq. (14)`, `main.tex:669–671`). -/
def stabClassRep (αx αy αz : ℕ) : Fin 4 → ChamonSite αx αy αz
  | ⟨0, _⟩ => (0, 1, 0)
  | ⟨1, _⟩ => (1, 0, 0)
  | ⟨2, _⟩ => (0, 0, 1)
  | ⟨3, _⟩ => (1, 1, 1)

/-- The four stabilizer classes $\mathcal{S}^{s_i}$ (`Eq. (14)`, `main.tex:665–667`):
all stabilizer sites congruent to $s_i$ modulo $(2, 2, 2)$. -/
def stabClass {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    Finset (ChamonStabSite αx αy αz) :=
  Finset.univ.filter fun s => siteMod2 s.1 = siteMod2 (stabClassRep αx αy αz i)

theorem mem_stabClass_iff {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) (s : ChamonStabSite αx αy αz) :
    s ∈ stabClass i ↔ siteMod2 s.1 = siteMod2 (stabClassRep αx αy αz i) := by
  simp [stabClass]

theorem siteMod2_add {αx αy αz : ℕ} (p q : ChamonSite αx αy αz) :
    siteMod2 (p + q) = siteMod2 p + siteMod2 q := by
  ext <;> simp [siteMod2]

private lemma siteMod2_exPlus_eq_exMinus {αx αy αz : ℕ} :
    siteMod2 (exPlus : ChamonSite αx αy αz) = siteMod2 (exMinus : ChamonSite αx αy αz) := by
  rw [exPlus_def, exMinus_def]; ext <;> simp [siteMod2]

private lemma siteMod2_eyPlus_eq_eyMinus {αx αy αz : ℕ} :
    siteMod2 (eyPlus : ChamonSite αx αy αz) = siteMod2 (eyMinus : ChamonSite αx αy αz) := by
  rw [eyPlus_def, eyMinus_def]; ext <;> simp [siteMod2]

private lemma siteMod2_ezPlus_eq_ezMinus {αx αy αz : ℕ} :
    siteMod2 (ezPlus : ChamonSite αx αy αz) = siteMod2 (ezMinus : ChamonSite αx αy αz) := by
  rw [ezPlus_def, ezMinus_def]; ext <;> simp [siteMod2]

private lemma sum_ite_stabClass {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) (q : ChamonSite αx αy αz) (hq : siteParity q = 1) :
    (∑ s ∈ stabClass i, if s.1 = q then (1 : ZMod 2) else 0) =
      if siteMod2 q = siteMod2 (stabClassRep αx αy αz i) then 1 else 0 := by
  by_cases hmem : (⟨q, hq⟩ : ChamonStabSite αx αy αz) ∈ stabClass i
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp [(mem_stabClass_iff i ⟨q, hq⟩).mp hmem]
    · intro s _ hne
      have : s.1 ≠ q := fun h => hne (Subtype.ext h)
      simp [this]
    · intro h; exact (h hmem).elim
  · rw [Finset.sum_eq_zero]
    · have hne : siteMod2 q ≠ siteMod2 (stabClassRep αx αy αz i) := by
        simpa [mem_stabClass_iff] using hmem
      simp [hne]
    · intro s hs
      have hne : s.1 ≠ q := fun h => by
        have heq : s = ⟨q, hq⟩ := Subtype.ext h
        exact hmem (heq ▸ hs)
      simp [hne]

/-- Every stabilizer site lies in a unique stabilizer class `stabClass i`. -/
theorem exists_stabClass_mem {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) : ∃ i : Fin 4, s ∈ stabClass i := by
  rcases s with ⟨⟨x, y, z⟩, hp⟩
  rw [siteParity_mk] at hp
  set mx := ZMod.castHom (dvd_mul_right 2 αx) (ZMod 2) x
  set my := ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2) y
  set mz := ZMod.castHom (dvd_mul_right 2 αz) (ZMod 2) z
  rcases zmod2_cases mx with hx | hx <;>
    rcases zmod2_cases my with hy | hy <;>
    rcases zmod2_cases mz with hz | hz
  · rw [hx, hy, hz] at hp; exact absurd hp (by decide)
  · exact ⟨2, (mem_stabClass_iff 2 ⟨(x, y, z), by rw [siteParity_mk]; exact hp⟩).mpr
      (by simp [stabClassRep, siteMod2, mx, my, mz, hx, hy, hz])⟩
  · exact ⟨0, (mem_stabClass_iff 0 ⟨(x, y, z), by rw [siteParity_mk]; exact hp⟩).mpr
      (by simp [stabClassRep, siteMod2, mx, my, mz, hx, hy, hz])⟩
  · rw [hx, hy, hz] at hp; exact absurd hp (by decide)
  · exact ⟨1, (mem_stabClass_iff 1 ⟨(x, y, z), by rw [siteParity_mk]; exact hp⟩).mpr
      (by simp [stabClassRep, siteMod2, mx, my, mz, hx, hy, hz])⟩
  · rw [hx, hy, hz] at hp; exact absurd hp (by decide)
  · rw [hx, hy, hz] at hp; exact absurd hp (by decide)
  · exact ⟨3, (mem_stabClass_iff 3 ⟨(x, y, z), by rw [siteParity_mk]; exact hp⟩).mpr
      (by simp [stabClassRep, siteMod2, mx, my, mz, hx, hy, hz])⟩

/-- **Lemma 2 (`lem_22222`, `main.tex:674–676`)**: for every stabilizer class $\mathcal{S}^{s_i}$
($i \in \{0,1,2,3\}$) and every Pauli error $(a, b)$, the number of excited stabilizers in
$\mathcal{S}^{s_i}$ is even (the sum of syndromes over $\mathcal{S}^{s_i}$ vanishes in
$\mathbb{Z}_2$). -/
theorem lemma2_even_excitations_in_class {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) (a b : ChamonData αx αy αz → ZMod 2) :
    ∑ s ∈ stabClass i, chamonSyndrome a b s = 0 := by
  have hdecomp : ∀ (v : ChamonData αx αy αz → ZMod 2),
      v = ∑ d ∈ Finset.univ.filter (fun d => v d = 1), siteInd d.1 := by
    intro v
    funext d
    simp only [Finset.sum_apply, siteInd_apply]
    by_cases hv : v d = 1
    · rw [Finset.sum_eq_single d]
      · simp [hv]
      · intro d' _ hne
        have : d.1 ≠ d'.1 := fun h => hne (Subtype.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hv⟩)).elim
    · have hv0 : v d = 0 := by
        rcases zmod2_cases (v d) with h | h
        · exact h
        · exact (hv h).elim
      rw [hv0, Finset.sum_eq_zero]
      intro d' hd'
      have hne : d.1 ≠ d'.1 := fun h => by
        have hdd' : d = d' := Subtype.ext h
        rw [hdd'] at hv
        exact hv (Finset.mem_filter.mp hd').2
      simp [hne]
  have hsingleZ : ∀ d : ChamonData αx αy αz,
      ∑ s ∈ stabClass i, chamonSyndrome 0 (siteInd d.1) s = 0 := by
    intro d
    simp_rw [chamonSyndrome_singleZ d.1 d.2, Finset.sum_add_distrib]
    have hx1 : siteParity (d.1 + exMinus) = 1 := by rw [map_add, d.2, siteParity_exMinus, zero_add]
    have hx2 : siteParity (d.1 + exPlus) = 1 := by rw [map_add, d.2, siteParity_exPlus, zero_add]
    have hy1 : siteParity (d.1 + eyMinus) = 1 := by rw [map_add, d.2, siteParity_eyMinus, zero_add]
    have hy2 : siteParity (d.1 + eyPlus) = 1 := by rw [map_add, d.2, siteParity_eyPlus, zero_add]
    rw [sum_ite_stabClass i _ hx1, sum_ite_stabClass i _ hx2,
      sum_ite_stabClass i _ hy1, sum_ite_stabClass i _ hy2]
    have hxm : siteMod2 (d.1 + exMinus) = siteMod2 (d.1 + exPlus) := by
      rw [siteMod2_add, siteMod2_add, siteMod2_exPlus_eq_exMinus]
    have hym : siteMod2 (d.1 + eyMinus) = siteMod2 (d.1 + eyPlus) := by
      rw [siteMod2_add, siteMod2_add, siteMod2_eyPlus_eq_eyMinus]
    rw [hxm, hym, zmod2_add_self, zero_add, zmod2_add_self]
  have hsingleX : ∀ d : ChamonData αx αy αz,
      ∑ s ∈ stabClass i, chamonSyndrome (siteInd d.1) 0 s = 0 := by
    intro d
    simp_rw [chamonSyndrome_singleX d.1 d.2, Finset.sum_add_distrib]
    have hy1 : siteParity (d.1 + eyMinus) = 1 := by rw [map_add, d.2, siteParity_eyMinus, zero_add]
    have hy2 : siteParity (d.1 + eyPlus) = 1 := by rw [map_add, d.2, siteParity_eyPlus, zero_add]
    have hz1 : siteParity (d.1 + ezMinus) = 1 := by rw [map_add, d.2, siteParity_ezMinus, zero_add]
    have hz2 : siteParity (d.1 + ezPlus) = 1 := by rw [map_add, d.2, siteParity_ezPlus, zero_add]
    rw [sum_ite_stabClass i _ hy1, sum_ite_stabClass i _ hy2,
      sum_ite_stabClass i _ hz1, sum_ite_stabClass i _ hz2]
    have hym : siteMod2 (d.1 + eyMinus) = siteMod2 (d.1 + eyPlus) := by
      rw [siteMod2_add, siteMod2_add, siteMod2_eyPlus_eq_eyMinus]
    have hzm : siteMod2 (d.1 + ezMinus) = siteMod2 (d.1 + ezPlus) := by
      rw [siteMod2_add, siteMod2_add, siteMod2_ezPlus_eq_ezMinus]
    rw [hym, hzm, zmod2_add_self, zero_add, zmod2_add_self]
  have hsplit : chamonSyndrome a b = chamonSyndrome a 0 + chamonSyndrome 0 b := by
    simpa using chamonSyndrome_add a 0 0 b
  rw [hsplit]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  have hA : ∑ s ∈ stabClass i, chamonSyndrome a 0 s = 0 := by
    conv_lhs => rw [hdecomp a]
    simp_rw [chamonSyndrome_sum_left]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun d _ => hsingleX d
  have hB : ∑ s ∈ stabClass i, chamonSyndrome 0 b s = 0 := by
    conv_lhs => rw [hdecomp b]
    simp_rw [chamonSyndrome_sum_right]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun d _ => hsingleZ d
  rw [hA, hB, add_zero]

/-! ### 3. Lemma 3, repaired Appendix B, counterexamples, and Example 1
(`main.tex:680–720, 952–971`) -/

/-- **Counterexample 1 (`lemma3_alphaY_two_counterexample`)**: When $\alpha_y = 2$,
the two second-nearest neighbors $s_0 - 2 e_y^+$ and $s_0 + 2 e_y^+$ coincide in
$\mathbb{Z}_{2\alpha_y} = \mathbb{Z}_4$, and by Lemma 2 no Pauli operator can flip the syndrome
of a single stabilizer alone. -/
theorem lemma3_alphaY_two_counterexample {αx αz : ℕ} [NeZero αx] [NeZero αz]
    (s₀ : ChamonStabSite αx 2 αz) :
    s₀.1 - (2 : ℕ) • eyPlus = s₀.1 + (2 : ℕ) • eyPlus ∧
    ∀ (a b : ChamonData αx 2 αz → ZMod 2),
      ¬ (∀ s : ChamonStabSite αx 2 αz,
          chamonSyndrome a b s = if s.1 = s₀.1 + (2 : ℕ) • eyPlus then 1 else 0) := by
  constructor
  · rw [eyPlus_def]
    ext
    · simp
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add, nsmul_eq_mul,
        Nat.cast_ofNat]
      have h4 : (2 : ZMod (2 * 2)) = -(2 : ZMod (2 * 2)) := by decide
      change s₀.1.2.1 - 2 * 1 = s₀.1.2.1 + 2 * 1
      rw [mul_one, sub_eq_add_neg, ← h4]
    · simp
  · intro a b hsyn
    have hpar : siteParity (s₀.1 + (2 : ℕ) • eyPlus) = 1 := by
      rw [map_add, s₀.2, map_nsmul, siteParity_eyPlus, nsmul_eq_mul]
      decide
    let s₁ : ChamonStabSite αx 2 αz := ⟨s₀.1 + (2 : ℕ) • eyPlus, hpar⟩
    obtain ⟨i, hi⟩ := exists_stabClass_mem s₁
    have h0 := lemma2_even_excitations_in_class i a b
    have h1 : ∑ s ∈ stabClass i, chamonSyndrome a b s = 1 := by
      rw [Finset.sum_eq_single s₁]
      · rw [hsyn s₁]; simp [s₁]
      · intro s _ hne
        have hne' : s.1 ≠ s₀.1 + (2 : ℕ) • eyPlus := fun h => hne (Subtype.ext h)
        rw [hsyn s]; simp only [hne', ite_false]
      · intro h; exact (h hi).elim
    rw [h1] at h0
    exact absurd h0 (by decide)

/-- Diagonal $Z$-chain indicator along $e_x^+ + e_y^+$ of length `L` starting at $s_0 + e_x^+$
(repaired Appendix B, `main.tex:962`). -/
def diagZChainPP {αx αy αz : ℕ} (s₀ : ChamonStabSite αx αy αz) (L : ℕ) :
    ChamonData αx αy αz → ZMod 2 :=
  ∑ k ∈ Finset.range L, siteInd (s₀.1 + exPlus + k • (exPlus + eyPlus))

/-- Diagonal $Z$-chain indicator along $e_x^+ + e_y^-$ of length `L` starting at $s_0 + e_x^+$
(repaired Appendix B, `main.tex:963`). -/
def diagZChainPM {αx αy αz : ℕ} (s₀ : ChamonStabSite αx αy αz) (L : ℕ) :
    ChamonData αx αy αz → ZMod 2 :=
  ∑ k ∈ Finset.range L, siteInd (s₀.1 + exPlus + k • (exPlus + eyMinus))

private lemma parity_diagZChainPP_pt {αx αy αz : ℕ} (s₀ : ChamonStabSite αx αy αz) (k : ℕ) :
    siteParity (s₀.1 + exPlus + k • (exPlus + eyPlus)) = 0 := by
  rw [map_add, map_add, s₀.2, siteParity_exPlus, map_nsmul, map_add,
    siteParity_exPlus, siteParity_eyPlus]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h2]

private lemma parity_diagZChainPM_pt {αx αy αz : ℕ} (s₀ : ChamonStabSite αx αy αz) (k : ℕ) :
    siteParity (s₀.1 + exPlus + k • (exPlus + eyMinus)) = 0 := by
  rw [map_add, map_add, s₀.2, siteParity_exPlus, map_nsmul, map_add,
    siteParity_exPlus, siteParity_eyMinus]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h2]

/-- Exact telescoping syndrome formula for `diagZChainPP s₀ L` for any length `L : ℕ`. -/
theorem chamonSyndrome_diagZChainPP {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s₀ : ChamonStabSite αx αy αz) (L : ℕ) (s : ChamonStabSite αx αy αz) :
    chamonSyndrome 0 (diagZChainPP s₀ L) s =
      (if s.1 = s₀.1 then 1 else 0) +
      (if s.1 = s₀.1 + exPlus + eyMinus then 1 else 0) +
      (if s.1 = s₀.1 + L • (exPlus + eyPlus) then 1 else 0) +
      (if s.1 = s₀.1 + exPlus + eyMinus + L • (exPlus + eyPlus) then 1 else 0) := by
  induction L with
  | zero =>
    simp only [diagZChainPP, Finset.range_zero, Finset.sum_empty, chamonSyndrome_zero,
      Pi.zero_apply, zero_smul, add_zero]
    ring_nf
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  | succ L ih =>
    have hsplit : diagZChainPP s₀ (L + 1) =
        diagZChainPP s₀ L + siteInd (s₀.1 + exPlus + L • (exPlus + eyPlus)) := by
      simp [diagZChainPP, Finset.sum_range_succ]
    rw [hsplit]
    have hadd := congrFun (chamonSyndrome_add 0 (diagZChainPP s₀ L)
      0 (siteInd (s₀.1 + exPlus + L • (exPlus + eyPlus)))) s
    simp only [add_zero, Pi.add_apply] at hadd
    rw [hadd, ih, chamonSyndrome_singleZ _ (parity_diagZChainPP_pt s₀ L)]
    have h1 : s₀.1 + exPlus + L • (exPlus + eyPlus) + exMinus =
        s₀.1 + L • (exPlus + eyPlus) := by rw [exMinus_eq_neg]; abel
    have h2 : s₀.1 + exPlus + L • (exPlus + eyPlus) + exPlus =
        s₀.1 + exPlus + eyMinus + (L + 1) • (exPlus + eyPlus) := by
      rw [add_smul, one_smul, eyMinus_eq_neg]; abel
    have h3 : s₀.1 + exPlus + L • (exPlus + eyPlus) + eyMinus =
        s₀.1 + exPlus + eyMinus + L • (exPlus + eyPlus) := by abel
    have h4 : s₀.1 + exPlus + L • (exPlus + eyPlus) + eyPlus =
        s₀.1 + (L + 1) • (exPlus + eyPlus) := by rw [add_smul, one_smul]; abel
    rw [h1, h2, h3, h4]
    ring_nf
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]

/-- Exact telescoping syndrome formula for `diagZChainPM s₀ L` for any length `L : ℕ`. -/
theorem chamonSyndrome_diagZChainPM {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s₀ : ChamonStabSite αx αy αz) (L : ℕ) (s : ChamonStabSite αx αy αz) :
    chamonSyndrome 0 (diagZChainPM s₀ L) s =
      (if s.1 = s₀.1 then 1 else 0) +
      (if s.1 = s₀.1 + exPlus + eyPlus then 1 else 0) +
      (if s.1 = s₀.1 + L • (exPlus + eyMinus) then 1 else 0) +
      (if s.1 = s₀.1 + exPlus + eyPlus + L • (exPlus + eyMinus) then 1 else 0) := by
  induction L with
  | zero =>
    simp only [diagZChainPM, Finset.range_zero, Finset.sum_empty, chamonSyndrome_zero,
      Pi.zero_apply, zero_smul, add_zero]
    ring_nf
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  | succ L ih =>
    have hsplit : diagZChainPM s₀ (L + 1) =
        diagZChainPM s₀ L + siteInd (s₀.1 + exPlus + L • (exPlus + eyMinus)) := by
      simp [diagZChainPM, Finset.sum_range_succ]
    rw [hsplit]
    have hadd := congrFun (chamonSyndrome_add 0 (diagZChainPM s₀ L)
      0 (siteInd (s₀.1 + exPlus + L • (exPlus + eyMinus)))) s
    simp only [add_zero, Pi.add_apply] at hadd
    rw [hadd, ih, chamonSyndrome_singleZ _ (parity_diagZChainPM_pt s₀ L)]
    have h1 : s₀.1 + exPlus + L • (exPlus + eyMinus) + exMinus =
        s₀.1 + L • (exPlus + eyMinus) := by rw [exMinus_eq_neg]; abel
    have h2 : s₀.1 + exPlus + L • (exPlus + eyMinus) + exPlus =
        s₀.1 + exPlus + eyPlus + (L + 1) • (exPlus + eyMinus) := by
      rw [add_smul, one_smul, eyMinus_eq_neg]; abel
    have h3 : s₀.1 + exPlus + L • (exPlus + eyMinus) + eyMinus =
        s₀.1 + (L + 1) • (exPlus + eyMinus) := by rw [add_smul, one_smul]; abel
    have h4 : s₀.1 + exPlus + L • (exPlus + eyMinus) + eyPlus =
        s₀.1 + exPlus + eyPlus + L • (exPlus + eyMinus) := by abel
    rw [h1, h2, h3, h4]
    ring_nf
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]

/-- **Counterexample 2 (`appendixB_off_by_one_counterexample`)**: For
$(\alpha_x, \alpha_y, \alpha_z) = (3, 5, 2)$ ($n_{xy} = 2$), using the literal Appendix B index
range $\mathbb{Z}_{2\alpha_x n_{xy} - 1}$ (`L = 11`, `main.tex:962–963`) excites four
spurious stabilizers (including `(1, 2, 0)` distinct from $s_0 \pm 2 e_y^+$) and leaves both
target stabilizers $(0, 1, 0)$ and $(0, 5, 0)$ unexcited. -/
theorem appendixB_off_by_one_counterexample :
    let s₀ : ChamonStabSite 3 5 2 := ⟨(0, 3, 0), by rw [siteParity_mk]; decide⟩
    let v := diagZChainPP s₀ 11 + diagZChainPM s₀ 11
    chamonSyndrome 0 v ⟨(1, 2, 0), by rw [siteParity_mk]; decide⟩ = 1 ∧
    chamonSyndrome 0 v ⟨(5, 4, 0), by rw [siteParity_mk]; decide⟩ = 1 ∧
    chamonSyndrome 0 v ⟨(1, 4, 0), by rw [siteParity_mk]; decide⟩ = 1 ∧
    chamonSyndrome 0 v ⟨(5, 2, 0), by rw [siteParity_mk]; decide⟩ = 1 ∧
    chamonSyndrome 0 v ⟨(0, 1, 0), by rw [siteParity_mk]; decide⟩ = 0 ∧
    chamonSyndrome 0 v ⟨(0, 5, 0), by rw [siteParity_mk]; decide⟩ = 0 := by
  intro s₀ v
  have hv : ∀ s : ChamonStabSite 3 5 2,
      chamonSyndrome 0 v s =
        chamonSyndrome 0 (diagZChainPP s₀ 11) s + chamonSyndrome 0 (diagZChainPM s₀ 11) s :=
    fun s => by simpa [v] using congrFun (chamonSyndrome_add 0 (diagZChainPP s₀ 11)
      0 (diagZChainPM s₀ 11)) s
  have hpp11 : (11 : ℕ) • (exPlus + eyPlus : ChamonSite 3 5 2) = (5, 1, 0) := by
    rw [exPlus_def, eyPlus_def]; decide
  have hpm11 : (11 : ℕ) • (exPlus + eyMinus : ChamonSite 3 5 2) = (5, 9, 0) := by
    rw [exPlus_def, eyMinus_def]; decide
  have hpe1 : (exPlus + eyMinus : ChamonSite 3 5 2) = (1, 9, 0) := by
    rw [exPlus_def, eyMinus_def]; decide
  have hpe2 : (exPlus + eyPlus : ChamonSite 3 5 2) = (1, 1, 0) := by
    rw [exPlus_def, eyPlus_def]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hv, chamonSyndrome_diagZChainPP, chamonSyndrome_diagZChainPM, hpp11, hpm11];
     simp only [s₀, add_assoc, hpe1, hpe2];
     decide)

private lemma exists_pos_mul_mod_eq_one {αx αy : ℕ} (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy) :
    ∃ n : ℕ, 1 ≤ n ∧ n < αy ∧ (n * αx) % αy = 1 := by
  have h0 : αy ≠ 0 := by omega
  have hbez := Nat.gcd_eq_gcd_ab αx αy
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set r : ℤ := (Nat.gcdA αx αy) % (αy : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrlt : r < αy := Int.emod_lt_of_pos _ (by omega)
  let n : ℕ := r.toNat
  have hn_cast : (n : ℤ) = r := Int.toNat_of_nonneg hr0
  have hn_lt : n < αy := by omega
  have hmodZ : ((n * αx : ℕ) : ℤ) % (αy : ℤ) = 1 := by
    have h1 : (n : ℤ) * αx ≡ Nat.gcdA αx αy * αx [ZMOD αy] := by
      rw [hn_cast]
      exact (Int.mod_modEq _ _).mul_right _
    have h2 : Nat.gcdA αx αy * αx ≡ 1 [ZMOD αy] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB αx αy, ?_⟩
      linarith [mul_comm (αx : ℤ) (Nat.gcdA αx αy)]
    have h3 := h1.trans h2
    rw [Int.ModEq] at h3
    rw [Nat.cast_mul, h3, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod : (n * αx) % αy = 1 := by
    rw [← Int.natCast_emod] at hmodZ
    exact_mod_cast hmodZ
  have hpos : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    rw [hn0, zero_mul, Nat.zero_mod] at hmod
    omega
  exact ⟨n, hpos, hn_lt, hmod⟩

/-- Minimal positive modular inverse $n_{xy} = \min\{n \in \mathbb{Z}^+ \mid n \alpha_x \equiv 1
\pmod{\alpha_y}\}$ (`main.tex:956`). -/
noncomputable def coprimeInv (αx αy : ℕ) (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy) : ℕ :=
  Nat.find (p := fun n => 1 ≤ n ∧ (n * αx) % αy = 1) <| by
    obtain ⟨n, hpos, _, hmod⟩ := exists_pos_mul_mod_eq_one hcop hy
    exact ⟨n, hpos, hmod⟩

theorem coprimeInv_spec {αx αy : ℕ} (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy) :
    1 ≤ coprimeInv αx αy hcop hy ∧ (coprimeInv αx αy hcop hy * αx) % αy = 1 :=
  Nat.find_spec (p := fun n => 1 ≤ n ∧ (n * αx) % αy = 1) _

theorem coprimeInv_lt {αx αy : ℕ} (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy) :
    coprimeInv αx αy hcop hy < αy := by
  obtain ⟨n, hpos, hlt, hmod⟩ := exists_pos_mul_mod_eq_one hcop hy
  exact lt_of_le_of_lt (Nat.find_min' _ ⟨hpos, hmod⟩) hlt

/-- Repaired Appendix B second-nearest-neighbor $Z$-vector
$P_Z(s_0) = Z|_{\mathcal{D}_z^{++, 2\alpha_x n_{xy}}} \cdot
Z|_{\mathcal{D}_z^{+-, 2\alpha_x n_{xy}}}$ with full chain length $L = 2\alpha_x n_{xy}$
(`main.tex:687–690, 960–968`). -/
noncomputable def secondNeighborZVec {αx αy αz : ℕ} (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy)
    (s₀ : ChamonStabSite αx αy αz) : ChamonData αx αy αz → ZMod 2 :=
  diagZChainPP s₀ (2 * αx * coprimeInv αx αy hcop hy) +
  diagZChainPM s₀ (2 * αx * coprimeInv αx αy hcop hy)

/-- The second-nearest-neighbor Pauli-$Z$ operator $P_Z(s_0)$ in `Matrix.pauliGroup`. -/
noncomputable def secondNeighborZOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy) (s₀ : ChamonStabSite αx αy αz) :
    Matrix.pauliGroup (ChamonData αx αy αz) :=
  pauliZUnitary (secondNeighborZVec hcop hy s₀)

private lemma chainLen_smul_pp {αx αy αz : ℕ} (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy) :
    (2 * αx * coprimeInv αx αy hcop hy) • (exPlus + eyPlus : ChamonSite αx αy αz) =
      (2 : ℕ) • eyPlus := by
  have hspec := (coprimeInv_spec hcop hy).2
  set n := coprimeInv αx αy hcop hy
  set q := n * αx / αy
  have hdiv : n * αx = αy * q + 1 := by
    have h := Nat.div_add_mod (n * αx) αy
    rw [hspec] at h
    exact h.symm
  rw [exPlus_def, eyPlus_def]
  simp only [Prod.mk_add_mk, Prod.smul_mk, nsmul_eq_mul, add_zero, zero_add, mul_one, mul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  · dsimp only
    have hmul : 2 * αx * n = (2 * αy) * q + 2 := by
      calc 2 * αx * n = 2 * (n * αx) := by ring
        _ = 2 * (αy * q + 1) := by rw [hdiv]
        _ = (2 * αy) * q + 2 := by ring
    rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private lemma chainLen_smul_pm {αx αy αz : ℕ} (hcop : Nat.Coprime αx αy) (hy : 2 ≤ αy) :
    (2 * αx * coprimeInv αx αy hcop hy) • (exPlus + eyMinus : ChamonSite αx αy αz) =
      (2 : ℕ) • eyMinus := by
  have hspec := (coprimeInv_spec hcop hy).2
  set n := coprimeInv αx αy hcop hy
  set q := n * αx / αy
  have hdiv : n * αx = αy * q + 1 := by
    have h := Nat.div_add_mod (n * αx) αy
    rw [hspec] at h
    exact h.symm
  rw [exPlus_def, eyMinus_def]
  simp only [Prod.mk_add_mk, Prod.smul_mk, nsmul_eq_mul, add_zero, zero_add, mul_one, mul_zero,
    mul_neg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  · dsimp only
    have hmul : 2 * αx * n = (2 * αy) * q + 2 := by
      calc 2 * αx * n = 2 * (n * αx) := by ring
        _ = 2 * (αy * q + 1) := by rw [hdiv]
        _ = (2 * αy) * q + 2 := by ring
    rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- **Lemma 3 (`lem_cijinlin`, `main.tex:687–690, 952–971`)**: Under $\gcd(\alpha_x, \alpha_y) = 1$
and $\alpha_y \ge 3$, the operator $P_Z(s_0)$ is supported entirely in the $xOy$ plane
$z = s_{0,z}$, excites precisely the two distinct second-nearest-neighbor stabilizers
$s_0 + 2 e_y^+$ and $s_0 - 2 e_y^+$, and commutes with every other stabilizer. -/
theorem lemma3_secondNeighborZ_syndrome {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hcop : Nat.Coprime αx αy) (hy : 3 ≤ αy) (s₀ : ChamonStabSite αx αy αz) :
    (s₀.1 + (2 : ℕ) • eyPlus ≠ s₀.1 + (2 : ℕ) • eyMinus) ∧
    (∀ d : ChamonData αx αy αz,
      secondNeighborZVec hcop (by omega) s₀ d ≠ 0 → d.1.2.2 = s₀.1.2.2) ∧
    (∀ s : ChamonStabSite αx αy αz,
      chamonSyndrome 0 (secondNeighborZVec hcop (by omega) s₀) s =
        (if s.1 = s₀.1 + (2 : ℕ) • eyPlus then 1 else 0) +
        (if s.1 = s₀.1 + (2 : ℕ) • eyMinus then 1 else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hy_eq : s₀.1.2.1 + (2 : ZMod (2 * αy)) = s₀.1.2.1 + -(2 : ZMod (2 * αy)) := by
      have := congrArg (fun p : ChamonSite αx αy αz => p.2.1) heq
      simpa [eyPlus_def, eyMinus_def] using this
    have h4 : (4 : ZMod (2 * αy)) = 0 := by
      have h2 := add_left_cancel hy_eq
      calc (4 : ZMod (2 * αy)) = (2 : ZMod (2 * αy)) + 2 := by ring
        _ = (2 : ZMod (2 * αy)) + -(2 : ZMod (2 * αy)) := by rw [← h2]
        _ = 0 := by ring
    have hdvd : 2 * αy ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (2 * αy)).mp (by simpa using h4)
    have hle : 2 * αy ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  · intro d hd
    by_contra hz
    have hpp : diagZChainPP s₀ (2 * αx * coprimeInv αx αy hcop (by omega)) d = 0 := by
      simp only [diagZChainPP, Finset.sum_apply, siteInd_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : d.1 ≠ s₀.1 + exPlus + k • (exPlus + eyPlus) := fun h =>
        hz (by simpa [exPlus_def, eyPlus_def] using
          congrArg (fun p : ChamonSite αx αy αz => p.2.2) h)
      simp only [hne, ite_false]
    have hpm : diagZChainPM s₀ (2 * αx * coprimeInv αx αy hcop (by omega)) d = 0 := by
      simp only [diagZChainPM, Finset.sum_apply, siteInd_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : d.1 ≠ s₀.1 + exPlus + k • (exPlus + eyMinus) := fun h =>
        hz (by simpa [exPlus_def, eyMinus_def] using
          congrArg (fun p : ChamonSite αx αy αz => p.2.2) h)
      simp only [hne, ite_false]
    exact hd (by simp [secondNeighborZVec, hpp, hpm])
  · intro s
    rw [secondNeighborZVec]
    have hadd := congrFun (chamonSyndrome_add
      0 (diagZChainPP s₀ (2 * αx * coprimeInv αx αy hcop (by omega)))
      0 (diagZChainPM s₀ (2 * αx * coprimeInv αx αy hcop (by omega)))) s
    simp only [add_zero, Pi.add_apply] at hadd
    rw [hadd, chamonSyndrome_diagZChainPP, chamonSyndrome_diagZChainPM,
      chainLen_smul_pp hcop (by omega), chainLen_smul_pm hcop (by omega)]
    have hc1 : s₀.1 + exPlus + eyMinus + (2 : ℕ) • eyPlus = s₀.1 + exPlus + eyPlus := by
      rw [show (2 : ℕ) • (eyPlus : ChamonSite αx αy αz) = eyPlus + eyPlus by
        rw [two_nsmul], eyMinus_eq_neg]; abel
    have hc2 : s₀.1 + exPlus + eyPlus + (2 : ℕ) • eyMinus = s₀.1 + exPlus + eyMinus := by
      rw [show (2 : ℕ) • (eyMinus : ChamonSite αx αy αz) = eyMinus + eyMinus by
        rw [two_nsmul], eyMinus_eq_neg]; abel
    rw [hc1, hc2]
    ring_nf
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]

/-- **Example 1 (`exa_chainexcit`, `main.tex:713–720`)**: For $\alpha_x = 3, \alpha_y = 5$
(arbitrary $\alpha_z \ge 1$), $n_{xy} = 2$, each diagonal $Z$-chain has length and Hamming weight
$12$ (all $12$ data qubits distinct), and their product excites precisely the two second-nearest
neighbors $s_0 \pm 2 e_y^+$. -/
theorem example1_chain_excitations {αz : ℕ} [NeZero αz] (s₀ : ChamonStabSite 3 5 αz) :
    coprimeInv 3 5 (by decide) (by decide) = 2 ∧
    (Finset.image (fun k : Fin 12 => s₀.1 + exPlus + k.1 • (exPlus + eyPlus))
      Finset.univ).card = 12 ∧
    (Finset.image (fun k : Fin 12 => s₀.1 + exPlus + k.1 • (exPlus + eyMinus))
      Finset.univ).card = 12 ∧
    ∀ s : ChamonStabSite 3 5 αz,
      chamonSyndrome 0 (diagZChainPP s₀ 12 + diagZChainPM s₀ 12) s =
        (if s.1 = s₀.1 + (2 : ℕ) • eyPlus then 1 else 0) +
        (if s.1 = s₀.1 + (2 : ℕ) • eyMinus then 1 else 0) := by
  have hn : coprimeInv 3 5 (by decide) (by decide) = 2 := by
    have hsp := coprimeInv_spec (αx := 3) (αy := 5) (by decide) (by decide)
    have hlt := coprimeInv_lt (αx := 3) (αy := 5) (by decide) (by decide)
    omega
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h1 : (a.1 : ZMod (2 * 3)) = (b.1 : ZMod (2 * 3)) := by
        have := congrArg (fun p : ChamonSite 3 5 αz => p.1) hab
        simpa [exPlus_def, eyPlus_def] using this
      have h2 : (a.1 : ZMod (2 * 5)) = (b.1 : ZMod (2 * 5)) := by
        have := congrArg (fun p : ChamonSite 3 5 αz => p.2.1) hab
        simpa [exPlus_def, eyPlus_def] using this
      have hm1 : a.1 % 6 = b.1 % 6 := by
        have := congrArg ZMod.val h1; simpa [ZMod.val_natCast] using this
      have hm2 : a.1 % 10 = b.1 % 10 := by
        have := congrArg ZMod.val h2; simpa [ZMod.val_natCast] using this
      exact Fin.ext (by omega)
  · rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h1 : (a.1 : ZMod (2 * 3)) = (b.1 : ZMod (2 * 3)) := by
        have := congrArg (fun p : ChamonSite 3 5 αz => p.1) hab
        simpa [exPlus_def, eyMinus_def] using this
      have h2 : -(a.1 : ZMod (2 * 5)) = -(b.1 : ZMod (2 * 5)) := by
        have := congrArg (fun p : ChamonSite 3 5 αz => p.2.1) hab
        simpa [exPlus_def, eyMinus_def] using this
      have h2' : (a.1 : ZMod (2 * 5)) = (b.1 : ZMod (2 * 5)) := neg_inj.mp h2
      have hm1 : a.1 % 6 = b.1 % 6 := by
        have := congrArg ZMod.val h1; simpa [ZMod.val_natCast] using this
      have hm2 : a.1 % 10 = b.1 % 10 := by
        have := congrArg ZMod.val h2'; simpa [ZMod.val_natCast] using this
      exact Fin.ext (by omega)
  · intro s
    have hlem := (lemma3_secondNeighborZ_syndrome (αx := 3) (αy := 5) (αz := αz)
      (by decide) (by decide) s₀).2.2 s
    simpa [secondNeighborZVec, hn] using hlem


/-- Shifting a stabilizer site by $2 e_y^+$ preserves odd parity. -/
theorem parity_add_two_eyPlus {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    siteParity (s.1 + (2 : ℕ) • eyPlus) = 1 := by
  rw [map_add, s.2, map_nsmul, siteParity_eyPlus, nsmul_eq_mul]
  decide

end

end Papers.arxiv_2303_05267
