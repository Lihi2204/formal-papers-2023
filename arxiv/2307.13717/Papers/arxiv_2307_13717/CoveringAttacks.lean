module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Durbet, Kevin Thiry-Atighehchi, Dorine
   Chagnon, Paul-Marie Grollemund, "Exploit the Leak: Understanding Risks in Biometric
   Matchers", arXiv:2307.13717v1, https://arxiv.org/abs/2307.13717v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2307_13717.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering-Code Exhaustive Search under Minimal Leakage (Section 3.1.1)

Formalizes Section 3.1.1 (`main.tex:273-292`) of `arXiv:2307.13717` on covering-code attacks
against the one-bit matcher `minimalOracle x ε`:

- **Ball volume & $q$-ary entropy** (`main.tex:284`): `card_hammingBall_eq_sum` and
  `qaryEntropy_formula` (re-exporting `TauCeti.card_hammingBall`, `TauCeti.hammingBallVolume_def`,
  and `Real.qaryEntropyBase_eq_logb`).
- **Unbounded adversary (`main.tex:280-285`)**: optimal covering code of size
  `TauCeti.minCoveringCard q n ε` queries at most `TauCeti.minCoveringCard q n ε` centers to find
  a valid template `y` with `hammingDist x y ≤ ε`, achieving asymptotic query complexity
  `q ^ (n * (1 - h_q(ρ)) + o(n))` for `ρ = ε / n ≤ 1 - 1 / q`.
- **Bounded adversary (`main.tex:287-291`)**: Chvátal's greedy set-cover algorithm
  (`Cslib.Algorithms.Lean.SetCover.greedy`) applied to the radius-`ε` Hamming balls produces an
  explicit covering code `greedyBallCover n q ε` whose size is bounded by
  `q ^ n * H(|B_{q,ε}|) / |B_{q,ε}| ≤ q ^ n * (log |B_{q,ε}| + 1) / |B_{q,ε}|`, again achieving
  asymptotic query complexity `q ^ (n * (1 - h_q(ρ)) + o(n))`.
- **Formalization note counterexamples**: demonstrates that the prose upper bounds
  `q ^ n * H(n) / |B_{q,ε}|` and `q ^ n * (ln n + 1) / |B_{q,ε}|` (`main.tex:288-290`) fall below
  even `TauCeti.minCoveringCard q n ε` at `n = 2, ε = 1` (`q = 3` and `q = 5`), whereas replacing
  `H(n)` with `H(|B_{q,ε}|)` yields Chvátal's true bound and preserves the asymptotic exponent.
-/

public section

namespace Papers.arxiv_2307_13717

open Cslib Filter Topology

/-! ### Covering-Code Query Attack -/

/-- Query the centers of a covering code `centers` against `minimalOracle`, returning the first
matching center. -/
def coveringAttack {n q : ℕ} (centers : List (Fin n → Fin q)) :
    OracleComp (constSpec n q Bool) (Option ((Fin n → Fin q) × Bool)) :=
  searchList id centers

/-- `coveringAttack centers` makes at most `centers.length` queries on every execution path. -/
theorem isQueryBounded_coveringAttack {n q : ℕ} (centers : List (Fin n → Fin q)) :
    OracleComp.IsQueryBounded (coveringAttack centers) centers.length :=
  isQueryBounded_searchList id centers

/-- If `centers` covers `Fin n → Fin q` with Hamming radius `ε`, then `coveringAttack centers`
finds a matching vector `y` with `hammingDist x y ≤ ε` for every hidden template `x`. -/
theorem runOracle_coveringAttack_spec {n q ε : ℕ} {centers : List (Fin n → Fin q)}
    (hcov : ∀ x : Fin n → Fin q, ∃ c ∈ centers, hammingDist x c ≤ ε) (x : Fin n → Fin q) :
    ∃ y ∈ centers, runOracle (minimalOracle x ε) (coveringAttack centers) = some (y, true) ∧
      hammingDist x y ≤ ε := by
  obtain ⟨c, hc, hdist⟩ := hcov x
  have hex : ∃ y ∈ centers, id (minimalOracle x ε y) = true :=
    ⟨c, hc, by simp [hdist]⟩
  obtain ⟨y, r, hres, hymem, hor, hr⟩ := runOracle_searchList_of_exists hex
  have hr_true : r = true := hr
  subst hr_true
  exact ⟨y, hymem, hres, minimalOracle_eq_true_iff.mp hor⟩

/-! ### Ball Volume, $q$-ary Entropy, and Optimal Covering (Unbounded Case) -/

/-- Cardinality formula for a radius-`ε` Hamming ball in `Fin n → Fin q` (`main.tex:284`). -/
theorem card_hammingBall_eq_sum {n q ε : ℕ} (x : Fin n → Fin q) :
    (TauCeti.hammingBall x ε).card = ∑ i ∈ Finset.range (ε + 1), n.choose i * (q - 1) ^ i := by
  rw [TauCeti.card_hammingBall, Fintype.card_fin, Fintype.card_fin, TauCeti.hammingBallVolume_def]

/-- The $q$-ary entropy identity `h_q(x) = x log_q(q - 1) - x log_q x - (1 - x) log_q(1 - x)`
(`main.tex:284`). -/
theorem qaryEntropy_formula (q : ℕ) (x : ℝ) :
    Real.qaryEntropyBase q x =
      x * Real.logb q ((q : ℝ) - 1) - x * Real.logb q x - (1 - x) * Real.logb q (1 - x) :=
  Real.qaryEntropyBase_eq_logb q x

/-- Sphere-covering lower bound on the optimal radius-`ε` covering size (`main.tex:283`). -/
theorem div_hammingBallVolume_le_minCoveringCard {q : ℕ} (hq : 1 ≤ q) (n ε : ℕ) :
    (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n ε : ℝ) ≤
      (TauCeti.minCoveringCard q n ε : ℝ) := by
  have hV : (0 : ℝ) < (TauCeti.hammingBallVolume q n ε : ℝ) :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n ε)
  rw [div_le_iff₀ hV]
  exact_mod_cast TauCeti.pow_le_minCoveringCard_mul_hammingBallVolume hq n ε

/-- **Unbounded adversary optimal-cover attack** (`main.tex:280-283`): there exists a list of
`TauCeti.minCoveringCard q n ε` queries whose adaptive program finds a vector within Hamming
distance `ε` of every hidden template `x : Fin n → Fin q`. -/
theorem exists_optimal_covering_attack {q : ℕ} (hq : 1 ≤ q) (n ε : ℕ) :
    ∃ centers : List (Fin n → Fin q),
      centers.length = TauCeti.minCoveringCard q n ε ∧
      OracleComp.IsQueryBounded (coveringAttack centers) (TauCeti.minCoveringCard q n ε) ∧
      ∀ x : Fin n → Fin q, ∃ y ∈ centers,
        runOracle (minimalOracle x ε) (coveringAttack centers) = some (y, true) ∧
          hammingDist x y ≤ ε := by
  classical
  obtain ⟨C, hCne, hCcard, hCrad⟩ := TauCeti.exists_code_of_minCoveringCard hq n ε
  let S : Finset (Fin n → Fin q) := C.toFinset
  refine ⟨S.toList, ?_, ?_, ?_⟩
  · have hlen : S.toList.length = Nat.card C := by
      rw [Finset.length_toList, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    exact hlen.trans hCcard
  · have hlen : S.toList.length = TauCeti.minCoveringCard q n ε := by
      rw [Finset.length_toList, ← hCcard, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    simpa [hlen] using isQueryBounded_coveringAttack S.toList
  · intro x
    have hcov : ∀ z : Fin n → Fin q, ∃ c ∈ S.toList, hammingDist z c ≤ ε := by
      intro z
      obtain ⟨c, hc, hball⟩ := (TauCeti.coveringRadius_le_iff hCne).mp hCrad z
      refine ⟨c, Finset.mem_toList.mpr (Set.mem_toFinset.mpr hc), ?_⟩
      simpa [hammingDist_comm] using TauCeti.mem_hammingBall.mp hball
    exact runOracle_coveringAttack_spec hcov x

/-- **Unbounded adversary asymptotic covering rate** (`main.tex:282-285`): for `2 ≤ q` and
`ρ ∈ [0, 1 - 1 / q]`, the optimal covering size satisfies
`K_q(n, ⌊ρ n⌋) = q ^ (n (1 - h_q(ρ)) + o(n))`. -/
theorem optimal_covering_asymptotic {q : ℕ} {ρ : ℝ} (hq : 2 ≤ q)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ))) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (TauCeti.minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) =
        (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q ρ) + err n) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := by linarith
  let err : ℕ → ℝ := fun n ↦
    Real.logb q (TauCeti.minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) -
      (n : ℝ) * (1 - Real.qaryEntropyBase q ρ)
  refine ⟨err, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto'
      (by filter_upwards [eventually_ge_atTop 1] with n hn h0; exact absurd h0 (by positivity))]
    have hlim := (TauCeti.tendsto_logb_minCoveringCard_div hq hρ).sub_const
      (1 - Real.qaryEntropyBase q ρ)
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp [err]
    rw [sub_div, mul_div_cancel_left₀ _ hn0]
  · intro n
    have hKpos : (0 : ℝ) < (TauCeti.minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) :=
      Nat.cast_pos.mpr (TauCeti.minCoveringCard_pos (by omega) n _)
    dsimp [err]
    rw [add_sub_cancel, Real.rpow_logb hqpos hq1.ne' hKpos]

/-! ### Greedy Set-Cover Adversary (Bounded Case) -/

/-- Explicit Chvátal greedy covering of `Fin n → Fin q` by radius-`ε` Hamming balls, using
`Cslib.Algorithms.Lean.SetCover.greedy`. -/
noncomputable def greedyBallCover (n q ε : ℕ) : List (Fin n → Fin q) :=
  Cslib.Algorithms.Lean.SetCover.greedy (fun c : Fin n → Fin q ↦ TauCeti.hammingBall c ε)
    (fun _ ↦ (1 : ℝ)) (allVectors n q) Finset.univ

/-- `greedyBallCover n q ε` covers every vector in `Fin n → Fin q` within Hamming distance `ε`. -/
theorem greedyBallCover_covers (n q ε : ℕ) :
    ∀ x : Fin n → Fin q, ∃ c ∈ greedyBallCover n q ε, hammingDist x c ≤ ε := by
  intro x
  have hcov : ∀ a ∈ (Finset.univ : Finset (Fin n → Fin q)),
      ∃ j ∈ allVectors n q, a ∈ TauCeti.hammingBall j ε :=
    fun a _ ↦ ⟨a, mem_allVectors a, TauCeti.self_mem_hammingBall a ε⟩
  obtain ⟨c, hc, hx⟩ := Cslib.Algorithms.Lean.SetCover.greedy_covers
    (w := fun _ : Fin n → Fin q ↦ (1 : ℝ)) hcov x (Finset.mem_univ x)
  exact ⟨c, hc, by simpa [hammingDist_comm] using TauCeti.mem_hammingBall.mp hx⟩

/-- **Chvátal greedy bound for Hamming ball covering** (corrected version of `main.tex:288`):
`|greedyBallCover n q ε| ≤ q ^ n * H(|B_{q,ε}|) / |B_{q,ε}|`. -/
theorem length_greedyBallCover_le_harmonic (q n ε : ℕ) :
    ((greedyBallCover n q ε).length : ℝ) ≤
      (q : ℝ) ^ n * (harmonic (TauCeti.hammingBallVolume q n ε) : ℝ) /
        (TauCeti.hammingBallVolume q n ε : ℝ) := by
  set V : ℕ := TauCeti.hammingBallVolume q n ε
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n ε)
  have hsum := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul_fractional
    (S := fun c : Fin n → Fin q ↦ TauCeti.hammingBall c ε)
    (w := fun _ ↦ (1 : ℝ))
    (J := allVectors n q)
    (U := (Finset.univ : Finset (Fin n → Fin q)))
    (C := (Finset.univ : Finset (Fin n → Fin q)))
    (x := fun _ ↦ (V : ℝ)⁻¹)
    (d := V)
    (hw := fun _ _ ↦ zero_le_one)
    (hCJ := fun j _ ↦ mem_allVectors j)
    (hx := fun _ _ ↦ inv_nonneg.mpr hVpos.le)
    (hcov := fun a _ ↦ by
      have hfilt : (Finset.univ.filter fun j : Fin n → Fin q ↦ a ∈ TauCeti.hammingBall j ε) =
          TauCeti.hammingBall a ε := by
        ext j
        simp [TauCeti.mem_hammingBall, hammingDist_comm]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, TauCeti.card_hammingBall,
        Fintype.card_fin, Fintype.card_fin]
      exact le_of_eq (mul_inv_cancel₀ hVpos.ne').symm)
    (hd := fun j _ ↦ by
      rw [Finset.inter_univ, TauCeti.card_hammingBall, Fintype.card_fin, Fintype.card_fin])
  have hlhs : ((greedyBallCover n q ε).map (fun _ ↦ (1 : ℝ))).sum =
      ((greedyBallCover n q ε).length : ℝ) := by
    simp [greedyBallCover]
  have hrhs : (∑ _j ∈ (Finset.univ : Finset (Fin n → Fin q)), (V : ℝ)⁻¹ * (1 : ℝ)) =
      (q : ℝ) ^ n / (V : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_fin, div_eq_mul_inv, mul_comm]
  change ((greedyBallCover n q ε).map (fun _ ↦ (1 : ℝ))).sum ≤ _ at hsum
  rw [hlhs, hrhs] at hsum
  calc
    ((greedyBallCover n q ε).length : ℝ) ≤ (harmonic V : ℝ) * ((q : ℝ) ^ n / (V : ℝ)) := hsum
    _ = (q : ℝ) ^ n * (harmonic V : ℝ) / (V : ℝ) := by ring

/-- Logarithmic upper bound on `greedyBallCover`:
`|greedyBallCover n q ε| ≤ q ^ n * (n log q + 1) / |B_{q,ε}|`. -/
theorem length_greedyBallCover_le_log {q : ℕ} (hq : 1 ≤ q) (n ε : ℕ) :
    ((greedyBallCover n q ε).length : ℝ) ≤
      (q : ℝ) ^ n * ((n : ℝ) * Real.log q + 1) /
        (TauCeti.hammingBallVolume q n ε : ℝ) := by
  set V : ℕ := TauCeti.hammingBallVolume q n ε
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n ε)
  have hlog_le : Real.log (V : ℝ) ≤ (n : ℝ) * Real.log q := by
    have hVle : (V : ℝ) ≤ (q : ℝ) ^ n := by
      exact_mod_cast TauCeti.hammingBallVolume_le_pow hq n ε
    calc
      Real.log (V : ℝ) ≤ Real.log ((q : ℝ) ^ n) := Real.log_le_log hVpos hVle
      _ = (n : ℝ) * Real.log q := Real.log_pow (q : ℝ) n
  have hH : (harmonic V : ℝ) ≤ (n : ℝ) * Real.log q + 1 := by
    linarith [harmonic_le_one_add_log V]
  refine (length_greedyBallCover_le_harmonic q n ε).trans ?_
  gcongr

/-- **Bounded adversary greedy-cover attack** (`main.tex:287-291`):
`coveringAttack (greedyBallCover n q ε)` finds a matching vector within Hamming distance `ε` of
every hidden template `x` using at most `q ^ n * H(|B_{q,ε}|) / |B_{q,ε}|` queries. -/
theorem greedy_covering_attack_spec (q n ε : ℕ) :
    OracleComp.IsQueryBounded (coveringAttack (greedyBallCover n q ε))
      (greedyBallCover n q ε).length ∧
    ((greedyBallCover n q ε).length : ℝ) ≤
      (q : ℝ) ^ n * (harmonic (TauCeti.hammingBallVolume q n ε) : ℝ) /
        (TauCeti.hammingBallVolume q n ε : ℝ) ∧
    ∀ x : Fin n → Fin q, ∃ y ∈ greedyBallCover n q ε,
      runOracle (minimalOracle x ε) (coveringAttack (greedyBallCover n q ε)) = some (y, true) ∧
        hammingDist x y ≤ ε :=
  ⟨isQueryBounded_coveringAttack _, length_greedyBallCover_le_harmonic q n ε,
    runOracle_coveringAttack_spec (greedyBallCover_covers n q ε)⟩

/-- Helper: `log_q (n * a + 1) / n → 0` for `a > 0`. -/
private lemma tendsto_logb_linear_add_one_div {q : ℕ} {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.logb q ((n : ℝ) * a + 1) / (n : ℝ)) atTop (nhds 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * a + 1) atTop atTop :=
    (Tendsto.atTop_mul_const ha tendsto_natCast_atTop_atTop).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have h1 := (Real.tendsto_pow_logb_div_mul_add_atTop (b := (q : ℝ)) a⁻¹ (-1 / a) 1
    (inv_ne_zero ha.ne')).comp hlin
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp [Function.comp_def]
  rw [pow_one]
  congr 1
  field_simp [ha.ne']
  ring

/-- **Bounded adversary asymptotic covering rate** (`main.tex:291`): for `2 ≤ q` and
`ρ ∈ [0, 1 - 1 / q]`, the Chvátal greedy cover size satisfies
`|greedyBallCover n q ⌊ρ n⌋| = q ^ (n (1 - h_q(ρ)) + o(n))`. -/
theorem greedy_covering_asymptotic {q : ℕ} {ρ : ℝ} (hq : 2 ≤ q)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ))) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, ((greedyBallCover n q ⌊ρ * n⌋₊).length : ℝ) =
        (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q ρ) + err n) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := by linarith
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hne : ∀ n : ℕ, 0 < (greedyBallCover n q ⌊ρ * n⌋₊).length := by
    intro n
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    obtain ⟨c, hc, _⟩ := greedyBallCover_covers n q ⌊ρ * n⌋₊ (fun _ ↦ ⟨0, by omega⟩)
    exact List.length_pos_of_mem hc
  have hlow : ∀ n : ℕ, (TauCeti.minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) ≤
      ((greedyBallCover n q ⌊ρ * n⌋₊).length : ℝ) := by
    intro n
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    let S : Finset (Fin n → Fin q) := (greedyBallCover n q ⌊ρ * n⌋₊).toFinset
    have hSne : (S : Set (Fin n → Fin q)).Nonempty := by
      obtain ⟨c, hc, _⟩ := greedyBallCover_covers n q ⌊ρ * n⌋₊ (fun _ ↦ ⟨0, by omega⟩)
      exact ⟨c, Finset.mem_coe.mpr (List.mem_toFinset.mpr hc)⟩
    have hrad : TauCeti.coveringRadius (S : Set (Fin n → Fin q)) ≤ ⌊ρ * n⌋₊ := by
      rw [TauCeti.coveringRadius_le_iff hSne]
      intro y
      obtain ⟨c, hc, hdist⟩ := greedyBallCover_covers n q ⌊ρ * n⌋₊ y
      exact ⟨c, Finset.mem_coe.mpr (List.mem_toFinset.mpr hc),
        TauCeti.mem_hammingBall.mpr (by simpa [hammingDist_comm] using hdist)⟩
    have hcard : Nat.card (S : Set (Fin n → Fin q)) ≤ (greedyBallCover n q ⌊ρ * n⌋₊).length := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact List.toFinset_card_le _
    exact_mod_cast (TauCeti.minCoveringCard_le_natCard hSne hrad).trans hcard
  have htend : Tendsto
      (fun n : ℕ ↦ Real.logb q ((greedyBallCover n q ⌊ρ * n⌋₊).length : ℝ) / n)
      atTop (nhds (1 - Real.qaryEntropyBase q ρ)) := by
    have hlo := TauCeti.tendsto_logb_minCoveringCard_div hq hρ
    have hhi : Tendsto (fun n : ℕ ↦
        1 - Real.logb q (TauCeti.hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) / n +
          Real.logb q ((n : ℝ) * Real.log q + 1) / n)
        atTop (nhds (1 - Real.qaryEntropyBase q ρ)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (TauCeti.tendsto_logb_hammingBallVolume_div hq hρ)
      simpa [add_zero] using h1.add (tendsto_logb_linear_add_one_div (q := q) hlogq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by positivity
      have hKpos : (0 : ℝ) < (TauCeti.minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) :=
        Nat.cast_pos.mpr (TauCeti.minCoveringCard_pos (by omega) n _)
      exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le hq1 hKpos (hlow n)) hn0.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by positivity
      have hGpos : (0 : ℝ) < ((greedyBallCover n q ⌊ρ * n⌋₊).length : ℝ) :=
        Nat.cast_pos.mpr (hne n)
      have hVpos : (0 : ℝ) < (TauCeti.hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) :=
        Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n _)
      have hlinpos : (0 : ℝ) < (n : ℝ) * Real.log q + 1 := by positivity
      have hlog := Real.logb_le_logb_of_le hq1 hGpos
        (length_greedyBallCover_le_log (by omega) n ⌊ρ * n⌋₊)
      rw [Real.logb_div (by positivity) hVpos.ne',
        Real.logb_mul (by positivity) hlinpos.ne',
        Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hn0.le
      have hsimp :
          ((n : ℝ) + Real.logb q ((n : ℝ) * Real.log q + 1) -
              Real.logb q (TauCeti.hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ)) / (n : ℝ) =
            1 - Real.logb q (TauCeti.hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) / (n : ℝ) +
              Real.logb q ((n : ℝ) * Real.log q + 1) / (n : ℝ) := by
        field_simp [hn0.ne']
        ring
      rwa [hsimp] at hdiv
  let err : ℕ → ℝ := fun n ↦
    Real.logb q ((greedyBallCover n q ⌊ρ * n⌋₊).length : ℝ) -
      (n : ℝ) * (1 - Real.qaryEntropyBase q ρ)
  refine ⟨err, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto'
      (by filter_upwards [eventually_ge_atTop 1] with n hn h0; exact absurd h0 (by positivity))]
    have hlim := htend.sub_const (1 - Real.qaryEntropyBase q ρ)
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp [err]
    rw [sub_div, mul_div_cancel_left₀ _ hn0]
  · intro n
    have hGpos : (0 : ℝ) < ((greedyBallCover n q ⌊ρ * n⌋₊).length : ℝ) :=
      Nat.cast_pos.mpr (hne n)
    dsimp [err]
    rw [add_sub_cancel, Real.rpow_logb hqpos hq1.ne' hGpos]

/-! ### Formalization Note Counterexamples for `main.tex:288-290` -/

/-- Any radius-`1` covering of the `q × q` Hamming grid `Fin 2 → Fin q` requires at least `q`
centers. -/
theorem le_minCoveringCard_two_one {q : ℕ} (hq : 1 ≤ q) :
    q ≤ TauCeti.minCoveringCard q 2 1 := by
  classical
  obtain ⟨C, hCne, hCcard, hCrad⟩ := TauCeti.exists_code_of_minCoveringCard hq 2 1
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin 2 → Fin q) := C.toFinset
  have hScard : S.card < q := by
    have : S.card = Nat.card C := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    omega
  have h0lt : (S.image fun c ↦ c 0).card < (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt hScard
  have h1lt : (S.image fun c ↦ c 1).card < (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt hScard
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card h0lt
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card h1lt
  let y : Fin 2 → Fin q := ![a, b]
  obtain ⟨c, hc, hball⟩ := (TauCeti.coveringRadius_le_iff hCne).mp hCrad y
  have hcS : c ∈ S := Set.mem_toFinset.mpr hc
  have hc0 : c 0 ≠ a := fun h ↦ ha (Finset.mem_image.mpr ⟨c, hcS, h⟩)
  have hc1 : c 1 ≠ b := fun h ↦ hb (Finset.mem_image.mpr ⟨c, hcS, h⟩)
  have hdist : hammingDist c y = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ c i ≠ y i) = Finset.univ := by
      ext i
      fin_cases i
      · simp [y, hc0]
      · simp [y, hc1]
    change (Finset.univ.filter fun i : Fin 2 ↦ c i ≠ y i).card = 2
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hle : hammingDist c y ≤ 1 := TauCeti.mem_hammingBall.mp hball
  omega

/-- Counterexample to the `q ^ n * H(n) / |B_{q,ε}|` formula in `main.tex:288`: at `q = 3, n = 2,
ε = 1`, `3 ^ 2 * H(2) / |B_{3,1}| = 27 / 10 < 3 ≤ minCoveringCard 3 2 1`. -/
theorem greedy_harmonic_n_counterexample :
    (3 : ℝ) ^ 2 * (harmonic 2 : ℝ) / (TauCeti.hammingBallVolume 3 2 1 : ℝ) <
      (TauCeti.minCoveringCard 3 2 1 : ℝ) := by
  have hV : TauCeti.hammingBallVolume 3 2 1 = 5 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hH : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hK : (3 : ℝ) ≤ (TauCeti.minCoveringCard 3 2 1 : ℝ) := by
    exact_mod_cast le_minCoveringCard_two_one (q := 3) (by omega)
  rw [hV, hH]
  linarith

/-- Counterexample to the `q ^ n * (ln n + 1) / |B_{q,ε}|` formula in `main.tex:290`: at
`q = 5, n = 2, ε = 1`, `5 ^ 2 * (ln 2 + 1) / |B_{5,1}| < 5 ≤ minCoveringCard 5 2 1`. -/
theorem greedy_log_n_counterexample :
    (5 : ℝ) ^ 2 * (Real.log 2 + 1) / (TauCeti.hammingBallVolume 5 2 1 : ℝ) <
      (TauCeti.minCoveringCard 5 2 1 : ℝ) := by
  have hV : TauCeti.hammingBallVolume 5 2 1 = 9 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hK : (5 : ℝ) ≤ (TauCeti.minCoveringCard 5 2 1 : ℝ) := by
    exact_mod_cast le_minCoveringCard_two_one (q := 5) (by omega)
  have hlog : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [hV]
  linarith

end Papers.arxiv_2307_13717
