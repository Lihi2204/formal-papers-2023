module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, "Skipping Scheme for Gate-hiding
   Garbled Circuits", arXiv:2312.02514v1, https://arxiv.org/abs/2312.02514v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02514.Defs
public import Papers.arxiv_2312_02514.Implicants
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
public import CslibFrontier.Crypto.Game.Statistical
public import CslibFrontier.Probability.IID
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.Garbling.Conventional
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Analysis: Sound Hop-2 Bounds, True Gate-Hiding Symmetry, and Section 4.2 Refutations

Formalizes Section 4.2 (`main.tex:637-919`) of `arXiv:2312.02514`, separating the sound
statistical-distance bounds from the irreparably false privacy claims:

## Main positive results

* `dist_uniformCiphertexts_filter_eq`, `untriggered_hop2_advantage_le`,
  `triggered_hop2_advantage_le`, `combined_hop2_bound_eq`, `negligible_combined_hop2_bound`:
  exact total-variation distance `1 - (1 - 2^{-λ})^m ≤ m · 2^{-λ}` and adversary advantage bounds
  for Hop 2 of `thm:untriggered_privacy` (`main.tex:742`), `thm:triggered_privacy`
  (`main.tex:846`), and `thm:privacy_with_trigger_state` (`main.tex:860`).
* `flipInputConventional`, `flipInputConventional_topo`, `flipInputConventional_evalCirc`:
  exact input-flip symmetry of gate-hiding circuits (`Φ_topo`-preserving transformation `C ↦ C'`
  explaining why swapping input wire labels changes the circuit).

## Section 4.2 refutations (under standard Lean axioms)

* `refute_symmetry_gc`, `refute_symmetry_gc_pointPermute`: refutes Lemma `lem:symmetry_gc`
  (`main.tex:880-887`) for every valid circuit garbling scheme (with a certified polytime
  adversary on `PointPermute.scheme` achieving advantage `1`).
* `refute_ut_simulator_hop1`, `refute_any_topo_simulator_pair_leak`: refutes Hop 1 of
  `thm:untriggered_privacy` (`main.tex:673-745`), `thm:triggered_privacy` (`main.tex:750-849`),
  `thm:privacy_with_trigger_state` (`main.tex:855-865`), and `lem:gc_oracle_equiv`
  (`main.tex:869-872`) via `uniqueSkipLeftCircuit` and `uniqueSkipRightCircuit`.
* `refute_security_oracle_tau_literal`, `refute_security_oracle_tau_bayesian`: refutes Theorem
  `thm:security_oracle_tau` (`main.tex:900-907`) both literally (gap `1 / 2`) and under uniform
  unknown inputs (optimal guessing probability increases from `≤ 1 / 4` to `3 / 8`, gap `1 / 8`).
* `refute_security_ss_prvInd_input`, `refute_security_ss_prvInd_gateHiding`,
  `refute_security_ss_not_prvSimSecure`, `nonvacuity_patched_pointPermute_refutation`: refutes
  Corollary `cor:security_ss` (`main.tex:912-915`) on canonical `Cslib.Crypto.Garbling.Scheme`
  carriers, showing that patching a `PrvSimSecure phiTopo` gate-hiding garbling scheme
  (`PointPermute.scheme family`) with the skipping scheme yields `prvIndAdvantage = 1` and
  destroys `Scheme.PrvSimSecure phiTopo`.
-/

public section

namespace Papers.arxiv_2312_02514

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability.PMF Cslib.Probability
open Turing.MultiTapeTM
open scoped Cslib.Crypto.Garbling Cslib.Crypto.Garbling.Scheme NNReal ENNReal

/-! ## Part 1: Sound Hop-2 Ciphertext Statistical-Distance Bounds (`main.tex:742, 846, 860`) -/

/-- Bernoulli's inequality in complement form: for `0 ≤ p ≤ 1` and `m : ℕ`,
`1 - (1 - p)^m ≤ m · p` (`main.tex:742, 846`). -/
theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpow : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- Uniform distribution over `m` independent `λ`-bit ciphertexts (`main.tex:707, 731`). -/
@[expose] noncomputable def uniformCiphertexts (lam m : ℕ) : PMF (Fin m → BitString lam) :=
  iid (PMF.uniformOfFintype (BitString lam)) m

/-- Event that none of `m` ciphertexts hits the forbidden decryption target `bad i`
(`main.tex:742, 846`). -/
@[expose] def validRejectionEvent {lam m : ℕ} (bad : Fin m → BitString lam) :
    Set (Fin m → BitString lam) :=
  {cs | ∀ i, cs i ≠ bad i}

/-- For `1 ≤ lam`, `validRejectionEvent bad` has a witness in the support of
`uniformCiphertexts lam m`. -/
theorem exists_mem_validRejectionEvent {lam m : ℕ} (hlam : 1 ≤ lam)
    (bad : Fin m → BitString lam) :
    ∃ cs ∈ validRejectionEvent bad, cs ∈ (uniformCiphertexts lam m).support := by
  let idx0 : Fin lam := ⟨0, hlam⟩
  refine ⟨fun i j => if j = idx0 then !(bad i j) else bad i j, ?_, ?_⟩
  · intro i h
    have h0 := congrFun h idx0
    simp only [↓reduceIte] at h0
    cases hb : bad i idx0 <;> simp [hb] at h0
  · simp only [uniformCiphertexts, mem_support_iid_iff]
    intro i
    exact mem_support_uniformOfFintype _

/-- **Exact Hop-2 statistical distance (`main.tex:742, 846`)**: the total-variation distance
between `m` uniformly sampled `λ`-bit ciphertexts and `m` uniform ciphertexts conditioned on
rejecting malicious decryption equals `1 - (1 - 2^{-λ})^m`. -/
theorem dist_uniformCiphertexts_filter_eq {lam m : ℕ} (hlam : 1 ≤ lam)
    (bad : Fin m → BitString lam) :
    dist (uniformCiphertexts lam m)
      ((uniformCiphertexts lam m).filter (validRejectionEvent bad)
        (exists_mem_validRejectionEvent hlam bad)) =
      1 - (1 - (2 : ℝ)⁻¹ ^ lam) ^ m := by
  classical
  rw [dist_filter]
  have hcardBit : Fintype.card (BitString lam) = 2 ^ lam := by
    simp [BitString]
  have hsum : ∑ cs : Fin m → BitString lam, (uniformCiphertexts lam m cs).toReal = 1 :=
    sum_toReal (uniformCiphertexts lam m)
  have hgood :
      ((uniformCiphertexts lam m).toOuterMeasure (validRejectionEvent bad)).toReal =
        (1 - (2 : ℝ)⁻¹ ^ lam) ^ m := by
    rw [toOuterMeasure_apply_toReal]
    have hmass : ∀ cs : Fin m → BitString lam,
        (uniformCiphertexts lam m cs).toReal = ((2 : ℝ)⁻¹ ^ lam) ^ m := by
      intro cs
      rw [uniformCiphertexts, iid_apply, ENNReal.toReal_prod]
      have hcard : ∀ i : Fin m, (PMF.uniformOfFintype (BitString lam) (cs i)).toReal =
          (2 : ℝ)⁻¹ ^ lam := by
        intro i
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          hcardBit, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
      simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcount :
        (Finset.univ.filter fun cs : Fin m → BitString lam => cs ∈ validRejectionEvent bad).card =
          (2 ^ lam - 1) ^ m := by
      have heq :
          (Finset.univ.filter fun cs : Fin m → BitString lam => cs ∈ validRejectionEvent bad) =
            Fintype.piFinset fun i : Fin m => Finset.univ.erase (bad i) := by
        ext cs
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact Iff.rfl
      rw [heq, Fintype.card_piFinset]
      have herase : ∀ i : Fin m, (Finset.univ.erase (bad i) : Finset (BitString lam)).card =
          2 ^ lam - 1 := by
        intro i
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardBit]
      simp [herase]
    calc
      _ = ∑ cs ∈ Finset.univ.filter
            (fun cs : Fin m → BitString lam => cs ∈ validRejectionEvent bad),
            ((2 : ℝ)⁻¹ ^ lam) ^ m := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun cs _ => ?_
            split_ifs with h
            · exact hmass cs
            · rfl
      _ = ((2 ^ lam - 1 : ℕ) : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ lam) ^ m := by
            rw [Finset.sum_const, hcount, nsmul_eq_mul, Nat.cast_pow]
      _ = (((2 ^ lam - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ lam) ^ m := by rw [← mul_pow]
      _ = (1 - (2 : ℝ)⁻¹ ^ lam) ^ m := by
            congr 1
            have hge1 : 1 ≤ 2 ^ lam := Nat.one_le_two_pow
            rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_mul,
              inv_pow, mul_inv_cancel₀ (pow_ne_zero lam (by norm_num))]
  rw [toOuterMeasure_apply_toReal]
  have hgood' := hgood
  rw [toOuterMeasure_apply_toReal] at hgood'
  have hpart :
      (∑ cs : Fin m → BitString lam,
        if cs ∈ (validRejectionEvent bad)ᶜ then (uniformCiphertexts lam m cs).toReal else 0) +
      (∑ cs : Fin m → BitString lam,
        if cs ∈ validRejectionEvent bad then (uniformCiphertexts lam m cs).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ cs : Fin m → BitString lam, (uniformCiphertexts lam m cs).toReal := by
            refine Finset.sum_congr rfl fun cs _ => ?_
            by_cases h : cs ∈ validRejectionEvent bad <;> simp [h]
      _ = 1 := hsum
  have hres :
      (∑ cs : Fin m → BitString lam,
        if cs ∈ (validRejectionEvent bad)ᶜ then (uniformCiphertexts lam m cs).toReal else 0) =
      1 - (1 - (2 : ℝ)⁻¹ ^ lam) ^ m := by
    linarith
  convert hres using 2
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- **Hop-2 distinguisher advantage bound (`main.tex:742, 846`)**: any randomized distinguisher
testing `m` uniform ciphertexts against `m` non-matching ciphertexts has distinguishing advantage
at most `m · 2^{-λ}`. -/
theorem advantage_uniformCiphertexts_filter_le {lam m : ℕ} (hlam : 1 ≤ lam)
    (bad : Fin m → BitString lam) (adv : (Fin m → BitString lam) → PMF Bool) :
    (Game.advantage ((uniformCiphertexts lam m).bind adv)
      (((uniformCiphertexts lam m).filter (validRejectionEvent bad)
        (exists_mem_validRejectionEvent hlam bad)).bind adv) : ℝ) ≤
      (m : ℝ) * (2 : ℝ)⁻¹ ^ lam := by
  rw [Game.advantage_eq_nndist, coe_nndist]
  calc
    dist ((uniformCiphertexts lam m).bind adv)
        (((uniformCiphertexts lam m).filter (validRejectionEvent bad)
          (exists_mem_validRejectionEvent hlam bad)).bind adv)
      ≤ dist (uniformCiphertexts lam m)
          ((uniformCiphertexts lam m).filter (validRejectionEvent bad)
            (exists_mem_validRejectionEvent hlam bad)) :=
        dist_bind_le _ _ adv
    _ = 1 - (1 - (2 : ℝ)⁻¹ ^ lam) ^ m := dist_uniformCiphertexts_filter_eq hlam bad
    _ ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ lam := by
        apply one_sub_pow_le_mul
        · positivity
        · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- **Hop 2 of Theorem `thm:untriggered_privacy` (`main.tex:742`)**: for `2 n_c` invalid
ciphertexts and `1 ≤ λ`, the distinguishing advantage is at most `n_c · 2^{-(λ - 1)}`. -/
theorem untriggered_hop2_advantage_le {lam nc : ℕ} (hlam : 1 ≤ lam)
    (bad : Fin (2 * nc) → BitString lam) (adv : (Fin (2 * nc) → BitString lam) → PMF Bool) :
    (Game.advantage ((uniformCiphertexts lam (2 * nc)).bind adv)
      (((uniformCiphertexts lam (2 * nc)).filter (validRejectionEvent bad)
        (exists_mem_validRejectionEvent hlam bad)).bind adv) : ℝ) ≤
      (nc : ℝ) * (2 : ℝ)⁻¹ ^ (lam - 1) := by
  have h := advantage_uniformCiphertexts_filter_le hlam bad adv
  have hrw : ((2 * nc : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ lam = (nc : ℝ) * (2 : ℝ)⁻¹ ^ (lam - 1) := by
    have hlam' : lam = (lam - 1) + 1 := (Nat.sub_add_cancel hlam).symm
    conv_lhs => rw [hlam']
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  exact h.trans_eq hrw

/-- **Hop 2 of Theorem `thm:triggered_privacy` (`main.tex:846`)**: when `1 ≤ t ≤ n_c` skip gates
trigger, the `2 n_c - t` invalid ciphertexts incur distinguishing advantage at most
`(2 n_c - 1) · 2^{-λ}`. -/
theorem triggered_hop2_advantage_le {lam nc t : ℕ} (hlam : 1 ≤ lam) (ht1 : 1 ≤ t) (htnc : t ≤ nc)
    (bad : Fin (2 * nc - t) → BitString lam)
    (adv : (Fin (2 * nc - t) → BitString lam) → PMF Bool) :
    (Game.advantage ((uniformCiphertexts lam (2 * nc - t)).bind adv)
      (((uniformCiphertexts lam (2 * nc - t)).filter (validRejectionEvent bad)
        (exists_mem_validRejectionEvent hlam bad)).bind adv) : ℝ) ≤
      ((2 * nc - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ lam := by
  have h := advantage_uniformCiphertexts_filter_le hlam bad adv
  have hle : ((2 * nc - t : ℕ) : ℝ) ≤ ((2 * nc - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * nc - t ≤ 2 * nc - 1 by omega)
  exact h.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- **Combined Hop-2 bound of Theorem `thm:privacy_with_trigger_state` (`main.tex:860`)**:
summing the untriggered bound `n_c · 2^{-(λ - 1)}` and the triggered bound `(2 n_c - 1) · 2^{-λ}`
equals `(4 n_c - 1) · 2^{-λ}`. -/
theorem combined_hop2_bound_eq {lam nc : ℕ} (hlam : 1 ≤ lam) (hnc : 1 ≤ nc) :
    (nc : ℝ) * (2 : ℝ)⁻¹ ^ (lam - 1) + ((2 * nc - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ lam =
      ((4 * nc - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ lam := by
  have h1 : lam = (lam - 1) + 1 := (Nat.sub_add_cancel hlam).symm
  have hpow : (2 : ℝ)⁻¹ ^ (lam - 1) = 2 * (2 : ℝ)⁻¹ ^ lam := by
    conv_rhs => rw [h1, pow_succ]
    ring
  rw [hpow, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The Hop-2 bound `(4 · nc(λ) - 1) · 2^{-λ}` is negligible in `λ` whenever the skip-gate count
`nc(λ)` is polynomially bounded (`Cslib.Crypto.Negligible`). -/
theorem negligible_combined_hop2_bound {nc : ℕ → ℕ} (hnc : Cslib.PolynomiallyBounded nc) :
    Negligible fun lam => (((4 * nc lam - 1 : ℕ) : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ lam) := by
  have hgeo : Negligible fun lam => ((2⁻¹ : ℝ≥0) ^ lam) :=
    negligible_geometric (by norm_num)
  have hpoly : Cslib.PolynomiallyBounded fun lam => 4 * nc lam := by
    obtain ⟨c, d, hbd⟩ := Cslib.polynomiallyBounded_iff_le.mp hnc
    exact Cslib.polynomiallyBounded_iff_le.mpr ⟨4 * c, d, fun n => by
      have := hbd n; nlinarith⟩
  refine negligible_of_le (hgeo.polynomiallyBounded_mul hpoly) fun lam => ?_
  have hle : ((4 * nc lam - 1 : ℕ) : ℝ≥0) ≤ ((4 * nc lam : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.sub_le (4 * nc lam) 1
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-! ## Part 2: True Input-Flip Symmetry of Gate-Hiding Circuits -/

/-- Flipping input wires specified by `δ : Fin f.n → Bool` inside the gate truth tables of a
conventional circuit `f`, leaving the circuit topology `(n, m, q, A, B)` strictly unchanged. -/
@[expose] def flipInputConventional (f : BooleanCircuit) (δ : Fin f.n → Bool) : BooleanCircuit where
  n := f.n
  m := f.m
  q := f.q
  A := f.A
  B := f.B
  G i a b :=
    let a' := if ha : 1 ≤ f.A i ∧ f.A i ≤ f.n then a ^^ δ ⟨f.A i - 1, by omega⟩ else a
    let b' := if hb : 1 ≤ f.B i ∧ f.B i ≤ f.n then b ^^ δ ⟨f.B i - 1, by omega⟩ else b
    f.G i a' b'

/-- Input-flipping preserves the topology `Φ_topo` identically. -/
theorem flipInputConventional_topo (f : BooleanCircuit) (δ : Fin f.n → Bool) :
    (flipInputConventional f δ).topo = f.topo := rfl

/-- Input-flipping preserves `ConventionalCircuit.IsValid`. -/
theorem flipInputConventional_isValid {f : BooleanCircuit} (hf : f.IsValid)
    (δ : Fin f.n → Bool) : (flipInputConventional f δ).IsValid := hf

/-- Wire-by-wire semantics of `flipInputConventional`: evaluating `flipInputConventional f δ` on
`x` produces the exact same gate-wire values as evaluating `f` on `x ⊕ δ`. -/
private theorem flipInputConventional_wires_gate {f : BooleanCircuit} (hf : f.IsValid)
    (δ : Fin f.n → Bool) (x : Fin f.n → Bool) :
    ∀ s ≤ f.q,
      ((flipInputConventional f δ).wires (List.ofFn x) s).drop f.n =
        (f.wires (List.ofFn fun i => x i ^^ δ i) s).drop f.n ∧
      ∀ (w : ℕ) (hw1 : 1 ≤ w), w ≤ f.n + s →
        ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s) w =
          if hw : w ≤ f.n then x ⟨w - 1, by omega⟩
          else ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s) w := by
  intro s hs
  induction s with
  | zero =>
    constructor
    · simp [ConventionalCircuit.wires, flipInputConventional]
    · intro w hw1 hwn
      have hwn' : w ≤ f.n := by omega
      simp only [hwn', ↓reduceDIte, ConventionalCircuit.wireVal, ConventionalCircuit.wires,
        flipInputConventional, List.length_ofFn, Nat.sub_self, List.replicate_zero,
        List.append_nil, List.take_of_length_le (by simp : (List.ofFn x).length ≤ f.n)]
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_ofFn]
  | succ s ih =>
    have hsq : s < f.q := hs
    obtain ⟨hdrop, hwire⟩ := ih hsq.le
    have hlen1 : ((flipInputConventional f δ).wires (List.ofFn x) s).length = f.n + s :=
      (flipInputConventional f δ).length_wires (List.ofFn x) hsq.le
    have hlen2 : (f.wires (List.ofFn fun i => x i ^^ δ i) s).length = f.n + s :=
      f.length_wires (List.ofFn fun i => x i ^^ δ i) hsq.le
    have hA1 : 1 ≤ f.A ⟨s, hsq⟩ := hf.one_le_A ⟨s, hsq⟩
    have hAB : f.A ⟨s, hsq⟩ < f.B ⟨s, hsq⟩ := hf.A_lt_B ⟨s, hsq⟩
    have hB : f.B ⟨s, hsq⟩ < f.n + 1 + s := hf.B_lt_gate ⟨s, hsq⟩
    have hA_le : f.A ⟨s, hsq⟩ ≤ f.n + s := by omega
    have hB_le : f.B ⟨s, hsq⟩ ≤ f.n + s := by omega
    have hwireA := hwire (f.A ⟨s, hsq⟩) hA1 hA_le
    have hwireB := hwire (f.B ⟨s, hsq⟩) (by omega) hB_le
    have hpref : ∀ t ≤ f.q, ∀ (k : ℕ) (hk : k < f.n),
        (f.wires (List.ofFn fun i => x i ^^ δ i) t)[k]? =
          some (x ⟨k, hk⟩ ^^ δ ⟨k, hk⟩) := by
      intro t ht k hk
      induction t with
      | zero =>
        simp only [ConventionalCircuit.wires, List.length_ofFn, Nat.sub_self,
          List.replicate_zero, List.append_nil,
          List.take_of_length_le (by simp : (List.ofFn fun i => x i ^^ δ i).length ≤ f.n)]
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
      | succ t' iht =>
        have ht' : t' < f.q := ht
        have hlt' : k < (f.wires (List.ofFn fun i => x i ^^ δ i) t').length := by
          rw [f.length_wires _ ht'.le]; omega
        simp only [ConventionalCircuit.wires, ht', ↓reduceDIte]
        rw [List.getElem?_append_left hlt']
        exact iht ht'.le
    have hvalA :
        (if ha : 1 ≤ f.A ⟨s, hsq⟩ ∧ f.A ⟨s, hsq⟩ ≤ f.n then
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.A ⟨s, hsq⟩) ^^ δ ⟨f.A ⟨s, hsq⟩ - 1, by omega⟩
        else
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.A ⟨s, hsq⟩)) =
        ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s)
          (f.A ⟨s, hsq⟩) := by
      rw [hwireA]
      by_cases hAn : f.A ⟨s, hsq⟩ ≤ f.n
      · simp only [hA1, hAn, and_self, ↓reduceDIte, ConventionalCircuit.wireVal]
        rw [hpref s hsq.le (f.A ⟨s, hsq⟩ - 1) (by omega), Option.getD_some]
      · simp [hAn]
    have hvalB :
        (if hb : 1 ≤ f.B ⟨s, hsq⟩ ∧ f.B ⟨s, hsq⟩ ≤ f.n then
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.B ⟨s, hsq⟩) ^^ δ ⟨f.B ⟨s, hsq⟩ - 1, by omega⟩
        else
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.B ⟨s, hsq⟩)) =
        ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s)
          (f.B ⟨s, hsq⟩) := by
      rw [hwireB]
      by_cases hBn : f.B ⟨s, hsq⟩ ≤ f.n
      · have hB1 : 1 ≤ f.B ⟨s, hsq⟩ := by omega
        simp only [hB1, hBn, and_self, ↓reduceDIte, ConventionalCircuit.wireVal]
        rw [hpref s hsq.le (f.B ⟨s, hsq⟩ - 1) (by omega), Option.getD_some]
      · simp [hBn]
    have hgate :
        (flipInputConventional f δ).G ⟨s, hsq⟩
          (ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            ((flipInputConventional f δ).A ⟨s, hsq⟩))
          (ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            ((flipInputConventional f δ).B ⟨s, hsq⟩)) =
        f.G ⟨s, hsq⟩
          (ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s) (f.A ⟨s, hsq⟩))
          (ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s)
            (f.B ⟨s, hsq⟩)) := by
      change f.G ⟨s, hsq⟩
        (if ha : 1 ≤ f.A ⟨s, hsq⟩ ∧ f.A ⟨s, hsq⟩ ≤ f.n then
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.A ⟨s, hsq⟩) ^^ δ ⟨f.A ⟨s, hsq⟩ - 1, by omega⟩
        else
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.A ⟨s, hsq⟩))
        (if hb : 1 ≤ f.B ⟨s, hsq⟩ ∧ f.B ⟨s, hsq⟩ ≤ f.n then
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.B ⟨s, hsq⟩) ^^ δ ⟨f.B ⟨s, hsq⟩ - 1, by omega⟩
        else
          ConventionalCircuit.wireVal ((flipInputConventional f δ).wires (List.ofFn x) s)
            (f.B ⟨s, hsq⟩)) = _
      rw [hvalA, hvalB]
    have hwires1 : (flipInputConventional f δ).wires (List.ofFn x) (s + 1) =
        (flipInputConventional f δ).wires (List.ofFn x) s ++
          [f.G ⟨s, hsq⟩
            (ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s)
              (f.A ⟨s, hsq⟩))
            (ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s)
              (f.B ⟨s, hsq⟩))] := by
      have hsq' : s < (flipInputConventional f δ).q := hsq
      conv_lhs => rw [ConventionalCircuit.wires]
      simp only [hsq', ↓reduceDIte]
      rw [hgate]
    have hwires2 : f.wires (List.ofFn fun i => x i ^^ δ i) (s + 1) =
        f.wires (List.ofFn fun i => x i ^^ δ i) s ++
          [f.G ⟨s, hsq⟩
            (ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s)
              (f.A ⟨s, hsq⟩))
            (ConventionalCircuit.wireVal (f.wires (List.ofFn fun i => x i ^^ δ i) s)
              (f.B ⟨s, hsq⟩))] := by
      simp [ConventionalCircuit.wires, hsq]
    constructor
    · rw [hwires1, hwires2, List.drop_append_of_le_length (by omega),
        List.drop_append_of_le_length (by omega), hdrop]
    · intro w hw1 hwle
      by_cases hwprev : w ≤ f.n + s
      · have hlt1 : w - 1 < ((flipInputConventional f δ).wires (List.ofFn x) s).length := by omega
        have hlt2 : w - 1 < (f.wires (List.ofFn fun i => x i ^^ δ i) s).length := by omega
        simp only [ConventionalCircuit.wireVal, hwires1, hwires2, List.getElem?_append_left hlt1,
          List.getElem?_append_left hlt2]
        exact hwire w hw1 hwprev
      · have hweq : w = f.n + s + 1 := by omega
        have hwn : ¬ w ≤ f.n := by omega
        simp only [hwn, ↓reduceDIte, ConventionalCircuit.wireVal, hwires1, hwires2]
        have hidx1 : w - 1 = ((flipInputConventional f δ).wires (List.ofFn x) s).length := by omega
        have hidx2 : w - 1 = (f.wires (List.ofFn fun i => x i ^^ δ i) s).length := by omega
        conv_lhs => rw [hidx1, List.getElem?_append_right le_rfl, Nat.sub_self]
        conv_rhs => rw [hidx2, List.getElem?_append_right le_rfl, Nat.sub_self]

/-- **True input-flip symmetry of gate-hiding circuits**: flipping input wires by `δ` in the
circuit's gate truth tables leaves `Φ_topo` invariant and satisfies
`(flipInputConventional f δ)(x) = f(x ⊕ δ)`. -/
theorem flipInputConventional_evalCirc {f : BooleanCircuit} (hf : f.IsValid)
    (δ : Fin f.n → Bool) (x : Fin f.n → Bool) :
    (flipInputConventional f δ).evalCirc (List.ofFn x) =
      f.evalCirc (List.ofFn fun i => x i ^^ δ i) := by
  have hdrop := (flipInputConventional_wires_gate hf δ x f.q le_rfl).1
  have hm : f.m ≤ f.q := hf.m_le_q
  change ((flipInputConventional f δ).wires (List.ofFn x) f.q).drop (f.n + f.q - f.m) =
    (f.wires (List.ofFn fun i => x i ^^ δ i) f.q).drop (f.n + f.q - f.m)
  have hsplit : f.n + f.q - f.m = f.n + (f.q - f.m) := by omega
  rw [hsplit, ← List.drop_drop, ← List.drop_drop, hdrop]

/-! ## Part 3: Refutation of Lemma `lem:symmetry_gc` (`main.tex:880-887`) -/

/-- Helper: if `f` is constant (`= b`) on the support of `p`, then `p.map f = PMF.pure b`. -/
private theorem pmf_map_eq_pure {α β : Type*} (p : PMF α) (f : α → β) (b : β)
    (h : ∀ a ∈ p.support, f a = b) : p.map f = PMF.pure b := by
  classical
  ext x
  rw [PMF.map_apply, PMF.pure_apply]
  split_ifs with hx
  · subst hx
    have hcongr : ∀ a, (if x = f a then p a else 0) = p a := fun a => by
      by_cases ha : a ∈ p.support
      · simp [h a ha]
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    simp_rw [hcongr]
    exact p.tsum_coe
  · have hcongr : ∀ a, (if x = f a then p a else 0) = 0 := fun a => by
      by_cases ha : a ∈ p.support
      · simp [h a ha, hx]
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    simp_rw [hcongr]
    simp

/-- Helper: if `f a = PMF.pure b` on the support of `p`, then `p.bind f = PMF.pure b`. -/
private theorem pmf_bind_eq_pure {α β : Type*} (p : PMF α) (f : α → PMF β) (b : β)
    (h : ∀ a ∈ p.support, f a = PMF.pure b) : p.bind f = PMF.pure b := by
  ext x
  rw [PMF.bind_apply, PMF.pure_apply]
  split_ifs with hx
  · subst hx
    have hcongr : ∀ a, p a * f a x = p a := fun a => by
      by_cases ha : a ∈ p.support
      · rw [h a ha, PMF.pure_apply_self, mul_one]
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    simp_rw [hcongr]
    exact p.tsum_coe
  · have hcongr : ∀ a, p a * f a x = 0 := fun a => by
      by_cases ha : a ∈ p.support
      · rw [h a ha, PMF.pure_apply_of_ne _ _ hx, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    simp_rw [hcongr]
    simp

/-- Explicit adversary distinguishing `(Φ(C̃), e, d)` from `(Φ(C̃), e', d)` on `and2Circuit`
(`x = [false, false]`, `y = [true, true]`): it evaluates `C̃` on `y` using the given encoding
information and checks whether decoding yields `C(y) = [true]`. -/
@[expose] def symDistinguisher (G : Scheme ValidCircuit) (g : Scheme.Garbled) : Bool :=
  decide (G.decode g.decInfo (G.evalGarbled g.fn (G.encode g.encInfo [true, true])) = some [true])

/-- For every efficient garbling scheme `G`, `symDistinguisher G` runs in deterministic
polynomial time (hence is a strict PPT adversary). -/
theorem symDistinguisher_polyTime {G : Scheme ValidCircuit}
    (hEff : G.IsEfficient encValidCircuit) :
    ComputableInPolyTime (symDistinguisher G) Scheme.encGarbled encBool := by
  have hfn : ComputableInPolyTime (fun g : Scheme.Garbled => g.fn) Scheme.encGarbled encBits :=
    Scheme.encGarbled_fn_polyTime .id'
  have henc : ComputableInPolyTime (fun g : Scheme.Garbled => g.encInfo)
      Scheme.encGarbled encBits :=
    Scheme.encGarbled_encInfo_polyTime .id'
  have hdec : ComputableInPolyTime (fun g : Scheme.Garbled => g.decInfo)
      Scheme.encGarbled encBits :=
    Scheme.encGarbled_decInfo_polyTime .id'
  have hX : ComputableInPolyTime (fun g : Scheme.Garbled => G.encode g.encInfo [true, true])
      Scheme.encGarbled encBits :=
    hEff.encode.comp (henc.prod (.const [true, true]))
  have hY : ComputableInPolyTime
      (fun g : Scheme.Garbled => G.evalGarbled g.fn (G.encode g.encInfo [true, true]))
      Scheme.encGarbled encBits :=
    hEff.evalGarbled.comp (hfn.prod hX)
  have hDec : ComputableInPolyTime
      (fun g : Scheme.Garbled =>
        G.decode g.decInfo (G.evalGarbled g.fn (G.encode g.encInfo [true, true])))
      Scheme.encGarbled (encOption encBits) :=
    hEff.decode.comp (hdec.prod hY)
  exact hDec.decide_eq' (.const (some [true]))

/-- **Refutation of Lemma `lem:symmetry_gc` (`main.tex:880-887`)**: for *every* valid circuit
garbling scheme `G` (`G.IsValid`, `G.IsCircuitScheme`), on the concrete non-constant circuit
`and2Circuit` with `x = [false, false]` and `y = [true, true]`, for *every* alternative encoding
`altEnc` satisfying `G.encode (altEnc k g) y = G.encode g.encInfo x` on the support of
`G.garble k and2Circuit`, the adversary `symDistinguisher G` achieves distinguishing advantage `1`
at every security parameter `k ≥ 1`, contradicting the claimed negligible bound `≤ ε(λ)`. -/
theorem refute_symmetry_gc (G : Scheme ValidCircuit)
    (hValid : G.IsValid) (hCirc : G.IsCircuitScheme)
    (altEnc : ℕ → Scheme.Garbled → List Bool)
    (hX : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G.garble k and2Circuit)).support,
      G.encode (altEnc k g) [true, true] = G.encode g.encInfo [false, false]) :
    (∀ k, 1 ≤ k →
      Game.advantage
        ((ProbComp.eval (G.garble k and2Circuit)).map (symDistinguisher G))
        ((ProbComp.eval (G.garble k and2Circuit)).map
          (fun g => symDistinguisher G ⟨g.fn, altEnc k g, g.decInfo⟩)) = 1) ∧
    ¬ ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ k, 1 ≤ k →
      Game.advantage
        ((ProbComp.eval (G.garble k and2Circuit)).map (symDistinguisher G))
        ((ProbComp.eval (G.garble k and2Circuit)).map
          (fun g => symDistinguisher G ⟨g.fn, altEnc k g, g.decInfo⟩)) ≤ ε k := by
  have h1 : ∀ k, 1 ≤ k →
      Game.advantage
        ((ProbComp.eval (G.garble k and2Circuit)).map (symDistinguisher G))
        ((ProbComp.eval (G.garble k and2Circuit)).map
          (fun g => symDistinguisher G ⟨g.fn, altEnc k g, g.decInfo⟩)) = 1 := by
    intro k hk
    have hreal :
        (ProbComp.eval (G.garble k and2Circuit)).map (symDistinguisher G) = PMF.pure true := by
      have hcongr : ∀ g ∈ (ProbComp.eval (G.garble k and2Circuit)).support,
          symDistinguisher G g = true := by
        intro g hg
        have hcorr := hValid.correct k hk and2Circuit [true, true]
          (by rw [(hCirc.1 and2Circuit).1]; rfl) g hg
        rw [hCirc.2 and2Circuit [true, true], evalCirc_and2Circuit true true] at hcorr
        simp [symDistinguisher, hcorr]
      exact pmf_map_eq_pure _ _ true hcongr
    have halt :
        (ProbComp.eval (G.garble k and2Circuit)).map
          (fun g => symDistinguisher G ⟨g.fn, altEnc k g, g.decInfo⟩) = PMF.pure false := by
      have hcongr : ∀ g ∈ (ProbComp.eval (G.garble k and2Circuit)).support,
          symDistinguisher G ⟨g.fn, altEnc k g, g.decInfo⟩ = false := by
        intro g hg
        have hcorr := hValid.correct k hk and2Circuit [false, false]
          (by rw [(hCirc.1 and2Circuit).1]; rfl) g hg
        rw [hCirc.2 and2Circuit [false, false], evalCirc_and2Circuit false false] at hcorr
        simp only [symDistinguisher, hX k hk g hg, hcorr]
        decide
      exact pmf_map_eq_pure _ _ false hcongr
    rw [hreal, halt, Game.advantage_pure_false]
    simp [Game.succProbability]
  refine ⟨h1, ?_⟩
  rintro ⟨ε, hneg, hle⟩
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    refine negligible_of_eventually_le hneg ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    exact ⟨1, fun k hk => h1 k hk ▸ hle k hk⟩
  exact not_negligible_const one_ne_zero hconst

/-- Direct negation form of `refute_symmetry_gc` (`lem:symmetry_gc`, `main.tex:880-887`): no
negligible function upper-bounds the distinguishing advantage between `e` and `altEnc`. -/
theorem not_symmetry_gc (G : Scheme ValidCircuit)
    (hValid : G.IsValid) (hCirc : G.IsCircuitScheme)
    (altEnc : ℕ → Scheme.Garbled → List Bool)
    (hX : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G.garble k and2Circuit)).support,
      G.encode (altEnc k g) [true, true] = G.encode g.encInfo [false, false]) :
    ¬ ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ k, 1 ≤ k →
      Game.advantage
        ((ProbComp.eval (G.garble k and2Circuit)).map (symDistinguisher G))
        ((ProbComp.eval (G.garble k and2Circuit)).map
          (fun g => symDistinguisher G ⟨g.fn, altEnc k g, g.decInfo⟩)) ≤ ε k :=
  (refute_symmetry_gc G hValid hCirc altEnc hX).2

/-- Concrete PPT refutation of Lemma `lem:symmetry_gc` on the canonical gate-hiding garbling
scheme `PointPermute.scheme family` (for every pseudorandom function `family`, which satisfies
`PrvSimSecure phiTopo`, `IsValid`, `IsCircuitScheme`, and `IsEfficient`). -/
theorem refute_symmetry_gc_pointPermute
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (PointPermute.scheme family).PrvSimSecure phiTopo encValidCircuit encValidTopo ∧
    ComputableInPolyTime (symDistinguisher (PointPermute.scheme family))
      Scheme.encGarbled encBool ∧
    ∀ altEnc : ℕ → Scheme.Garbled → List Bool,
      (∀ k, 1 ≤ k →
        ∀ g ∈ (ProbComp.eval ((PointPermute.scheme family).garble k and2Circuit)).support,
          (PointPermute.scheme family).encode (altEnc k g) [true, true] =
            (PointPermute.scheme family).encode g.encInfo [false, false]) →
      ¬ ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ k, 1 ≤ k →
        Game.advantage
          ((ProbComp.eval ((PointPermute.scheme family).garble k and2Circuit)).map
            (symDistinguisher (PointPermute.scheme family)))
          ((ProbComp.eval ((PointPermute.scheme family).garble k and2Circuit)).map
            (fun g => symDistinguisher (PointPermute.scheme family)
              ⟨g.fn, altEnc k g, g.decInfo⟩)) ≤ ε k := by
  refine ⟨hprf.prvSim_pointPermute,
    symDistinguisher_polyTime (PointPermute.scheme_isEfficient hprf.polyTime), ?_⟩
  intro altEnc hX
  exact (refute_symmetry_gc (PointPermute.scheme family) (PointPermute.scheme_isValid family)
    (PointPermute.scheme_isCircuitScheme family) altEnc hX).2

/-! ## Part 4: Refutation of Hop 1 (`thm:untriggered_privacy`, `thm:triggered_privacy`,
`thm:privacy_with_trigger_state`, `lem:gc_oracle_equiv`, `main.tex:673-872`) -/

/-- Canonical unordered wire pair `{i, j}` (`i < j`) of a 6-input circuit (`15` pairs). -/
@[ext] structure WirePair6 where
  /-- Smaller wire index. -/
  i : Fin 6
  /-- Larger wire index. -/
  j : Fin 6
  /-- Strict ordering `i < j`. -/
  hlt : i < j
  deriving DecidableEq

/-- The pair `(0, 1)` in `WirePair6` (unique skippable pair of `uniqueSkipLeftCircuit`). -/
@[expose] def pair01 : WirePair6 := ⟨0, 1, by decide⟩

/-- The pair `(2, 3)` in `WirePair6` (unique skippable pair of `uniqueSkipRightCircuit`). -/
@[expose] def pair23 : WirePair6 := ⟨2, 3, by decide⟩

/-- `WirePair6` is nonempty (witnessed by `pair01`). -/
instance instNonemptyWirePair6 : Nonempty WirePair6 := ⟨pair01⟩

/-- `WirePair6` is finite (`15` unordered pairs of 6 input wires). -/
instance instFintypeWirePair6 : Fintype WirePair6 :=
  Fintype.ofEquiv { p : Fin 6 × Fin 6 // p.1 < p.2 }
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.i, p.j), p.hlt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- There are exactly 15 unordered wire pairs among 6 input wires. -/
theorem card_wirePair6 : Fintype.card WirePair6 = 15 := by decide

/-- **Refutation of Hop 1 (`fig:ut_game_simulator`, `main.tex:702, 741`)**: on
`uniqueSkipLeftCircuit` (whose unique skippable wire pair is `pair01`), a simulator choosing a
single wire pair uniformly at random from `WirePair6` (`15` pairs) is distinguished from the real
untriggered skipping scheme with advantage `14 / 15`, which strictly exceeds the claimed bound
`n_c · 2^{-(λ - 1)} = 2^{-(λ - 1)}` for every `λ ≥ 2`. -/
theorem refute_ut_simulator_hop1 :
    let distAdv : WirePair6 → Bool := fun p => decide (p = pair01)
    let advVal := Game.advantage
      ((PMF.pure pair01).map distAdv)
      ((PMF.uniformOfFintype WirePair6).map distAdv)
    (advVal : ℝ) = 14 / 15 ∧
    ∀ lam : ℕ, 2 ≤ lam → (1 : ℝ) * (2 : ℝ)⁻¹ ^ (lam - 1) < (advVal : ℝ) := by
  intro distAdv advVal
  have hreal : ((PMF.pure pair01).map distAdv true).toReal = 1 := by
    simp [distAdv]
  have hsim : ((PMF.uniformOfFintype WirePair6).map distAdv true).toReal = 1 / 15 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
      split_ifs <;> simp)]
    rw [Finset.sum_eq_single pair01]
    · simp only [distAdv, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, card_wirePair6, Nat.cast_ofNat, ENNReal.toReal_ofNat, one_div]
    · intro p _ hp
      simp [distAdv, hp]
    · intro h
      exact absurd (Finset.mem_univ pair01) h
  have hadv : (advVal : ℝ) = 14 / 15 := by
    dsimp only [advVal]
    rw [Game.coe_advantage]
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hreal, hsim]
    norm_num
  refine ⟨hadv, fun lam hlam => ?_⟩
  rw [hadv]
  have hpow : (2 : ℝ)⁻¹ ^ (lam - 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]

/-- Direct negation form of `refute_ut_simulator_hop1` (`main.tex:702, 741`): the claimed
untriggered bound `1 · 2^{-(λ - 1)}` fails for `λ ≥ 2`. -/
theorem not_ut_simulator_hop1 :
    ¬ ∀ lam : ℕ, 2 ≤ lam →
      (Game.advantage
        ((PMF.pure pair01).map fun p => decide (p = pair01))
        ((PMF.uniformOfFintype WirePair6).map fun p => decide (p = pair01)) : ℝ) ≤
      (1 : ℝ) * (2 : ℝ)⁻¹ ^ (lam - 1) := by
  intro hle
  have hlt := refute_ut_simulator_hop1.2 2 le_rfl
  linarith [hle 2 le_rfl]

/-- Untriggered input `x_ut = [false, true, false, true, true, true]` yielding output `[false]`
and untriggered skip state (`τ_st = false`) on both `uniqueSkipLeftCircuit` and
`uniqueSkipRightCircuit`. -/
@[expose] def sharedUntriggeredInput : List Bool := [false, true, false, true, true, true]

/-- Both `uniqueSkipLeftCircuit` and `uniqueSkipRightCircuit` output `[false]` on
`sharedUntriggeredInput`. -/
theorem evalCirc_uniqueSkip_shared :
    uniqueSkipLeftCircuit.1.evalCirc sharedUntriggeredInput = [false] ∧
    uniqueSkipRightCircuit.1.evalCirc sharedUntriggeredInput = [false] := by
  exact ⟨evalCirc_uniqueSkipLeftCircuit false true false true true true,
    evalCirc_uniqueSkipRightCircuit false true false true true true⟩

/-- **Universal topology+oracle simulator impossibility (`thm:untriggered_privacy`,
`thm:privacy_with_trigger_state`, `lem:gc_oracle_equiv`, `main.tex:673-872`)**: because
`uniqueSkipLeftCircuit` and `uniqueSkipRightCircuit` share identical topology `Φ_topo`, identical
output `[false]`, and identical trigger state `τ_st = false` on `sharedUntriggeredInput`, yet
have disjoint unique skippable wire pairs (`pair01 ≠ pair23`), *every* simulator depending only
on `(Φ_topo(C), C(x), τ_st)` incurs advantage at least `1 / 2` on at least one of the two
circuits. -/
theorem refute_any_topo_simulator_pair_leak
    (sim : ValidTopo × List Bool × Bool → PMF WirePair6) :
    let distAdv : WirePair6 → Bool := fun p => decide (p = pair01)
    let simLeft := sim (phiTopo.phi uniqueSkipLeftCircuit,
      uniqueSkipLeftCircuit.1.evalCirc sharedUntriggeredInput, false)
    let simRight := sim (phiTopo.phi uniqueSkipRightCircuit,
      uniqueSkipRightCircuit.1.evalCirc sharedUntriggeredInput, false)
    (1 : ℝ≥0) ≤
      Game.advantage ((PMF.pure pair01).map distAdv) (simLeft.map distAdv) +
      Game.advantage ((PMF.pure pair23).map distAdv) (simRight.map distAdv) := by
  intro distAdv simLeft simRight
  have hsim_eq : simLeft = simRight := by
    dsimp only [simLeft, simRight]
    rw [uniqueSkip_topo_eq, evalCirc_uniqueSkip_shared.1, evalCirc_uniqueSkip_shared.2]
  have h1 : Game.advantage ((PMF.pure pair01).map distAdv) ((PMF.pure pair23).map distAdv) = 1 := by
    have hp1 : (PMF.pure pair01).map distAdv = PMF.pure true := by simp [distAdv]
    have hp2 : (PMF.pure pair23).map distAdv = PMF.pure false := by
      have hne : pair23 ≠ pair01 := by decide
      simp [distAdv, hne]
    rw [hp1, hp2, Game.advantage_pure_false]
    simp [Game.succProbability]
  rw [← h1, hsim_eq]
  calc
    Game.advantage ((PMF.pure pair01).map distAdv) ((PMF.pure pair23).map distAdv)
      ≤ Game.advantage ((PMF.pure pair01).map distAdv) (simRight.map distAdv) +
        Game.advantage (simRight.map distAdv) ((PMF.pure pair23).map distAdv) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage ((PMF.pure pair01).map distAdv) (simRight.map distAdv) +
        Game.advantage ((PMF.pure pair23).map distAdv) (simRight.map distAdv) := by
        rw [Game.advantage_comm (simRight.map distAdv)]

/-- Direct negation form of `refute_any_topo_simulator_pair_leak` (`main.tex:673-872`): no
`(Φ_topo, C(x), τ_st)` simulator achieves advantage strictly below `1 / 2` on both circuits. -/
theorem not_any_topo_simulator_pair_leak
    (sim : ValidTopo × List Bool × Bool → PMF WirePair6) :
    let distAdv : WirePair6 → Bool := fun p => decide (p = pair01)
    let simLeft := sim (phiTopo.phi uniqueSkipLeftCircuit,
      uniqueSkipLeftCircuit.1.evalCirc sharedUntriggeredInput, false)
    let simRight := sim (phiTopo.phi uniqueSkipRightCircuit,
      uniqueSkipRightCircuit.1.evalCirc sharedUntriggeredInput, false)
    ¬ ((Game.advantage ((PMF.pure pair01).map distAdv) (simLeft.map distAdv) : ℝ) < 1 / 2 ∧
       (Game.advantage ((PMF.pure pair23).map distAdv) (simRight.map distAdv) : ℝ) < 1 / 2) := by
  intro distAdv simLeft simRight ⟨hl, hr⟩
  have hsum : (1 : ℝ) ≤
      (Game.advantage ((PMF.pure pair01).map distAdv) (simLeft.map distAdv) : ℝ) +
      (Game.advantage ((PMF.pure pair23).map distAdv) (simRight.map distAdv) : ℝ) := by
    exact_mod_cast refute_any_topo_simulator_pair_leak sim
  linarith

/-! ## Part 5: Refutation of Theorem `thm:security_oracle_tau` (`main.tex:900-907`) -/

/-- **Literal refutation of Theorem `thm:security_oracle_tau` (`main.tex:900-907`)**: on
`and3Circuit` and `x = [false, false, false]` (where the trigger-state oracle `𝒪_τ` returns
`true`), the constant-time oracle adversary querying its single-bit oracle and returning `x` iff
the oracle outputs `true` guesses `x` with probability `1` given `𝒪_τ` versus `1 / 2` given a
uniform random bit oracle `H`, giving gap `1 / 2` (not negligible). -/
theorem refute_security_oracle_tau_literal :
    let target : List Bool := [false, false, false]
    let oracleAdv : Bool → List Bool := fun bit => if bit then target else [true, true, true]
    let pH := (PMF.uniformOfFintype Bool).map (fun b => decide (oracleAdv b = target))
    let pTau := (PMF.pure true).map (fun b => decide (oracleAdv b = target))
    Game.advantage pH pTau = 1 / 2 ∧
    ¬ ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ k, 1 ≤ k → Game.advantage pH pTau ≤ ε k := by
  intro target oracleAdv pH pTau
  have hTau : (pTau true).toReal = 1 := by
    simp [pTau, oracleAdv]
  have hH : (pH true).toReal = 1 / 2 := by
    simp only [pH, PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
      Fintype.card_bool]
    have hne : ([true, true, true] : List Bool) ≠ target := by decide
    simp only [oracleAdv, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, decide_true, hne,
      decide_false, add_zero, ENNReal.toReal_inv, Nat.cast_ofNat, ENNReal.toReal_ofNat, one_div]
  have hadv : Game.advantage pH pTau = 1 / 2 := by
    apply NNReal.eq
    rw [Game.coe_advantage]
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hH, hTau]
    norm_num
  refine ⟨hadv, ?_⟩
  rintro ⟨ε, hneg, hle⟩
  have hconst : Negligible (fun _ : ℕ => (1 / 2 : ℝ≥0)) := by
    refine negligible_of_eventually_le hneg ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    exact ⟨1, fun k hk => hadv ▸ hle k hk⟩
  exact not_negligible_const (by norm_num) hconst

/-- Direct negation form of `refute_security_oracle_tau_literal` (`main.tex:900-907`). -/
theorem not_security_oracle_tau_literal :
    let target : List Bool := [false, false, false]
    let oracleAdv : Bool → List Bool := fun bit => if bit then target else [true, true, true]
    let pH := (PMF.uniformOfFintype Bool).map (fun b => decide (oracleAdv b = target))
    let pTau := (PMF.pure true).map (fun b => decide (oracleAdv b = target))
    ¬ ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ k, 1 ≤ k → Game.advantage pH pTau ≤ ε k :=
  refute_security_oracle_tau_literal.2

/-- **Bayesian unknown-input refutation of Theorem `thm:security_oracle_tau` (`main.tex:900-907`)**:
for a uniformly random input `x : Fin 3 → Bool` to `and3Circuit` (`x₀ ∧ x₁ ∧ x₂`) with skip gate
on `(0, 1)` triggering on `{(false, false), (false, true)}` (i.e., `τ(x) = !x 0`):
1. Every randomized (even unbounded) predictor seeing only the output `s = C(x)` guesses `x` with
   probability at most `1 / 4`.
2. An explicit deterministic predictor seeing `(s = C(x), τ(x))` guesses `x` with probability
   `3 / 8`, exceeding the ideal-output upper bound by `1 / 8`. -/
theorem refute_security_oracle_tau_bayesian :
    let outOf : (Fin 3 → Bool) → Bool := fun x => x 2 && (x 0 && x 1)
    let tauOf : (Fin 3 → Bool) → Bool := fun x => !(x 0)
    (∀ pred : Bool → PMF (Fin 3 → Bool),
      (∑ x : Fin 3 → Bool, (pred (outOf x) x).toReal) / 8 ≤ (1 / 4 : ℝ)) ∧
    ∃ predTau : Bool → Bool → (Fin 3 → Bool),
      (∑ x : Fin 3 → Bool, if predTau (outOf x) (tauOf x) = x then (1 : ℝ) else 0) / 8 =
        (3 / 8 : ℝ) := by
  intro outOf tauOf
  constructor
  · intro pred
    have hsplit :
        ∑ x : Fin 3 → Bool, (pred (outOf x) x).toReal =
          (∑ x : Fin 3 → Bool, if outOf x = true then (pred true x).toReal else 0) +
          (∑ x : Fin 3 → Bool, if outOf x = false then (pred false x).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases h : outOf x <;> simp
    have hleTrue :
        ∑ x : Fin 3 → Bool, (if outOf x = true then (pred true x).toReal else 0) ≤ 1 := by
      calc
        _ ≤ ∑ x : Fin 3 → Bool, (pred true x).toReal :=
            Finset.sum_le_sum fun x _ => by
              split_ifs
              · exact le_rfl
              · exact ENNReal.toReal_nonneg
        _ = 1 := sum_toReal (pred true)
    have hleFalse :
        ∑ x : Fin 3 → Bool, (if outOf x = false then (pred false x).toReal else 0) ≤ 1 := by
      calc
        _ ≤ ∑ x : Fin 3 → Bool, (pred false x).toReal :=
            Finset.sum_le_sum fun x _ => by
              split_ifs
              · exact le_rfl
              · exact ENNReal.toReal_nonneg
        _ = 1 := sum_toReal (pred false)
    linarith
  · refine ⟨fun s τ =>
      if s then ![true, true, true]
      else if τ then ![false, false, false]
      else ![true, true, false], ?_⟩
    have h3 : (∑ x : Fin 3 → Bool,
        if (if outOf x then ![true, true, true]
            else if tauOf x then ![false, false, false]
            else ![true, true, false]) = x
        then (1 : ℝ) else 0) = 3 := by
      have hcard :
          (Finset.univ.filter fun x : Fin 3 → Bool =>
            (if outOf x then ![true, true, true]
             else if tauOf x then ![false, false, false]
             else ![true, true, false]) = x).card = 3 := by
        decide
      rw [← Finset.sum_filter]
      simp [hcard]
    rw [h3]

/-- Direct negation form of `refute_security_oracle_tau_bayesian` (`main.tex:900-907`): no bound
`≤ 1 / 4` (the ideal-output optimum) holds across all `(s, τ)` predictors. -/
theorem not_security_oracle_tau_bayesian :
    let outOf : (Fin 3 → Bool) → Bool := fun x => x 2 && (x 0 && x 1)
    let tauOf : (Fin 3 → Bool) → Bool := fun x => !(x 0)
    ¬ ∀ predTau : Bool → Bool → (Fin 3 → Bool),
      (∑ x : Fin 3 → Bool, if predTau (outOf x) (tauOf x) = x then (1 : ℝ) else 0) / 8 ≤
        (1 / 4 : ℝ) := by
  intro outOf tauOf hall
  obtain ⟨predTau, hpred⟩ := refute_security_oracle_tau_bayesian.2
  linarith [hall predTau]

/-! ## Part 6: Refutation of Corollary `cor:security_ss` (`main.tex:912-915`) -/

/-- Query `(and3Circuit, [false, false, false])` where skip gate `(0, 1)` triggers. -/
@[expose] def qAnd3Trig : Query ValidCircuit := ⟨and3Circuit, [false, false, false]⟩

/-- Query `(and3Circuit, [true, true, false])` where skip gate `(0, 1)` does not trigger. -/
@[expose] def qAnd3NoTrig : Query ValidCircuit := ⟨and3Circuit, [true, true, false]⟩

/-- Query `(xor3Circuit, [false, false, false])` with identical topology and output as `qAnd3Trig`,
but zero skippable wire pairs. -/
@[expose] def qXor3 : Query ValidCircuit := ⟨xor3Circuit, [false, false, false]⟩

/-- **Refutation of Corollary `cor:security_ss` (input-privacy `PrvInd` violation)**:
for any circuit garbling scheme `G_SS` equipped with a skipping evaluator `evalSS` that triggers
on `qAnd3Trig` and does not trigger on `qAnd3NoTrig`, the valid `prv.ind` challenge pair
`(qAnd3Trig, qAnd3NoTrig)` (same circuit, same `Φ_topo`, same output `[false]`) is distinguished
with `prvIndAdvantage = 1` at every security parameter `k ≥ 1`. -/
theorem refute_security_ss_prvInd_input (G_SS : Scheme ValidCircuit)
    (hCirc : G_SS.IsCircuitScheme)
    (evalSS : List Bool → List Bool → Option (List Bool))
    (hTrig : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G_SS.garble k and3Circuit)).support,
      (evalSS g.fn (G_SS.encode g.encInfo [false, false, false])).isSome = true)
    (hNoTrig : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G_SS.garble k and3Circuit)).support,
      (evalSS g.fn (G_SS.encode g.encInfo [true, true, false])).isSome = false) :
    let adv : PrvIndAdversary ValidCircuit Unit :=
      { choose := fun _ => pure (⟨qAnd3NoTrig, qAnd3Trig⟩, ())
        guess := fun _ v =>
          pure (match v with | some view => (evalSS view.fn view.input).isSome | none => false) }
    ∀ k, 1 ≤ k → prvIndAdvantage G_SS phiTopo k adv = 1 := by
  intro adv k hk
  have hvalid : prvIndValid G_SS phiTopo ⟨qAnd3NoTrig, qAnd3Trig⟩ := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · dsimp only [qAnd3NoTrig]; rw [(hCirc.1 and3Circuit).1]; rfl
    · dsimp only [qAnd3NoTrig, qAnd3Trig]; rw [(hCirc.1 and3Circuit).1]; rfl
    · dsimp only [qAnd3NoTrig, qAnd3Trig]
      rw [hCirc.2 and3Circuit, hCirc.2 and3Circuit,
        evalCirc_and3Circuit true true false, evalCirc_and3Circuit false false false]
      rfl
  have hf : ProbComp.eval (prvIndExperiment G_SS phiTopo k adv false) = PMF.pure false := by
    simp only [prvIndExperiment, adv, hvalid, ↓reduceIte, MessagePair.select_false,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    simp only [Scheme.prvView, qAnd3NoTrig, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine pmf_bind_eq_pure _ _ false fun g hg => ?_
    simp [hNoTrig k hk g hg]
  have ht : ProbComp.eval (prvIndExperiment G_SS phiTopo k adv true) = PMF.pure true := by
    simp only [prvIndExperiment, adv, hvalid, ↓reduceIte, MessagePair.select_true,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    simp only [Scheme.prvView, qAnd3Trig, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine pmf_bind_eq_pure _ _ true fun g hg => ?_
    simp [hTrig k hk g hg]
  rw [prvIndAdvantage, Experiment.advantage, hf, ht, Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Refutation of Corollary `cor:security_ss` (gate-hiding `PrvInd` violation)**:
on the valid `prv.ind` pair `(qXor3, qAnd3Trig)` (identical topology `Φ_topo`, identical input
`[false, false, false]`, identical output `[false]`), any skipping evaluator triggering on
`qAnd3Trig` and absent/non-triggering on `qXor3` yields `prvIndAdvantage = 1`. -/
theorem refute_security_ss_prvInd_gateHiding (G_SS : Scheme ValidCircuit)
    (hCirc : G_SS.IsCircuitScheme)
    (evalSS : List Bool → List Bool → Option (List Bool))
    (hTrig : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G_SS.garble k and3Circuit)).support,
      (evalSS g.fn (G_SS.encode g.encInfo [false, false, false])).isSome = true)
    (hXor : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G_SS.garble k xor3Circuit)).support,
      (evalSS g.fn (G_SS.encode g.encInfo [false, false, false])).isSome = false) :
    let adv : PrvIndAdversary ValidCircuit Unit :=
      { choose := fun _ => pure (⟨qXor3, qAnd3Trig⟩, ())
        guess := fun _ v =>
          pure (match v with | some view => (evalSS view.fn view.input).isSome | none => false) }
    ∀ k, 1 ≤ k → prvIndAdvantage G_SS phiTopo k adv = 1 := by
  intro adv k hk
  have hvalid : prvIndValid G_SS phiTopo ⟨qXor3, qAnd3Trig⟩ := by
    refine ⟨and3Circuit_topo_eq_xor3Circuit.symm, ?_, ?_, ?_⟩
    · dsimp only [qXor3]; rw [(hCirc.1 xor3Circuit).1]; rfl
    · dsimp only [qXor3, qAnd3Trig]; rw [(hCirc.1 xor3Circuit).1]; rfl
    · dsimp only [qXor3, qAnd3Trig]
      rw [hCirc.2 xor3Circuit, hCirc.2 and3Circuit,
        evalCirc_xor3Circuit false false false, evalCirc_and3Circuit false false false]
      rfl
  have hf : ProbComp.eval (prvIndExperiment G_SS phiTopo k adv false) = PMF.pure false := by
    simp only [prvIndExperiment, adv, hvalid, ↓reduceIte, MessagePair.select_false,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    simp only [Scheme.prvView, qXor3, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine pmf_bind_eq_pure _ _ false fun g hg => ?_
    simp [hXor k hk g hg]
  have ht : ProbComp.eval (prvIndExperiment G_SS phiTopo k adv true) = PMF.pure true := by
    simp only [prvIndExperiment, adv, hvalid, ↓reduceIte, MessagePair.select_true,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    simp only [Scheme.prvView, qAnd3Trig, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine pmf_bind_eq_pure _ _ true fun g hg => ?_
    simp [hTrig k hk g hg]
  rw [prvIndAdvantage, Experiment.advantage, hf, ht, Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- Explicit `TwoStage` `prv.sim` adversary breaking simulation privacy of any patched skipping
scheme: stage 1 samples a uniform bit `b` and queries `qAnd3Trig` (`b = true`) or `qAnd3NoTrig`
(`b = false`); stage 2 checks whether `(evalSS view.fn view.input).isSome == b`. -/
@[expose] noncomputable def skipPrvSimAdversary (triggerTest : List Bool → List Bool → Bool) :
    ℕ → PrvSimAdversary ValidCircuit Bool :=
  fun _ =>
    { choose := fun _ => do
        let b ← ProbComp.uniform Bool
        return (if b then qAnd3Trig else qAnd3NoTrig, b)
      guess := fun b v =>
        pure (v.elim false fun view => triggerTest view.fn view.input == b) }

/-- `skipPrvSimAdversary` is uniform strict PPT (`TwoStage.IsPPT`) whenever `triggerTest` is
computable in polynomial time. -/
theorem isPPT_skipPrvSimAdversary {triggerTest : List Bool → List Bool → Bool}
    (htest : ComputableInPolyTime (fun p : List Bool × List Bool => triggerTest p.1 p.2)
      (encPair encBits encBits) encBool) :
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encOption encPrvView)
      encBool encBool (skipPrvSimAdversary triggerTest) := by
  constructor
  · have hchoose : ComputableInPolyTime
        (fun p : (ℕ × Unit) × Bool => (if p.2 then qAnd3Trig else qAnd3NoTrig, p.2))
        (encPair (encPair encUnary encUnit) encBool)
        (encPair (encQuery ValidCircuit encValidCircuit) encBool) := by
      have hb : ComputableInPolyTime (fun p : (ℕ × Unit) × Bool => p.2)
          (encPair (encPair encUnary encUnit) encBool) encBool := .snd _ _
      exact (hb.ite (.const qAnd3Trig) (.const qAnd3NoTrig)).prod hb
    exact (isPPTOn_uniform_bool (encPair encUnary encUnit)).bind_with hchoose.isPPTOn
  · let E := encPair encUnary (encPair encBool (encOption encPrvView))
    have hsnd : ComputableInPolyTime
        (fun x : ℕ × Bool × Option PrvView => x.2.2) E (encOption encPrvView) :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have hbody : ComputableInPolyTime
        (fun p : (ℕ × Bool × Option PrvView) × PrvView =>
          triggerTest p.2.fn p.2.input == p.1.2.1)
        (encPair E encPrvView) encBool := by
      have hp2 : ComputableInPolyTime (fun p : (ℕ × Bool × Option PrvView) × PrvView => p.2)
          (encPair E encPrvView) encPrvView := .snd _ _
      have hviewFn : ComputableInPolyTime
          (fun p : (ℕ × Bool × Option PrvView) × PrvView => p.2.fn)
          (encPair E encPrvView) encBits := encPrvView_fn_polyTime hp2
      have hviewIn : ComputableInPolyTime
          (fun p : (ℕ × Bool × Option PrvView) × PrvView => p.2.input)
          (encPair E encPrvView) encBits := encPrvView_input_polyTime hp2
      have hb : ComputableInPolyTime
          (fun p : (ℕ × Bool × Option PrvView) × PrvView => p.1.2.1)
          (encPair E encPrvView) encBool :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
      exact (htest.comp (hviewFn.prod hviewIn)).beq hb
    have hguess : ComputableInPolyTime
        (fun x : ℕ × Bool × Option PrvView =>
          x.2.2.elim false fun view => triggerTest view.fn view.input == x.2.1) E encBool :=
      hsnd.optionElimWithInput (.const false) hbody
    exact hguess.isPPTOn

/-- **Refutation of Corollary `cor:security_ss` (`¬ Scheme.PrvSimSecure phiTopo`)**:
any patched circuit garbling scheme with a polynomial-time skipping trigger test `triggerTest`
that returns `true` on `qAnd3Trig` and `false` on `qAnd3NoTrig` is **not** `PrvSimSecure` over
`phiTopo` (every simulator incurs `prvSimAdvantage = 1 / 2` against the PPT adversary
`skipPrvSimAdversary triggerTest`). -/
theorem refute_security_ss_not_prvSimSecure (G_SS : Scheme ValidCircuit)
    (hCirc : G_SS.IsCircuitScheme)
    (triggerTest : List Bool → List Bool → Bool)
    (htest : ComputableInPolyTime (fun p : List Bool × List Bool => triggerTest p.1 p.2)
      (encPair encBits encBits) encBool)
    (hTrig : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G_SS.garble k and3Circuit)).support,
      triggerTest g.fn (G_SS.encode g.encInfo [false, false, false]) = true)
    (hNoTrig : ∀ k, 1 ≤ k → ∀ g ∈ (ProbComp.eval (G_SS.garble k and3Circuit)).support,
      triggerTest g.fn (G_SS.encode g.encInfo [true, true, false]) = false) :
    ¬ G_SS.PrvSimSecure phiTopo encValidCircuit encValidTopo := by
  intro hsec
  obtain ⟨S, _, hneg⟩ :=
    hsec Bool encBool (skipPrvSimAdversary triggerTest) (isPPT_skipPrvSimAdversary htest)
  have hadv : ∀ k, 1 ≤ k →
      prvSimAdvantage G_SS phiTopo k (S k) (skipPrvSimAdversary triggerTest k) = 1 / 2 := by
    intro k hk
    have hlen1 : ([false, false, false] : List Bool).length = G_SS.inLen and3Circuit := by
      rw [(hCirc.1 and3Circuit).1]; rfl
    have hlen0 : ([true, true, false] : List Bool).length = G_SS.inLen and3Circuit := by
      rw [(hCirc.1 and3Circuit).1]; rfl
    have hreal :
        ProbComp.eval (prvSimExperiment G_SS phiTopo k (S k)
          (skipPrvSimAdversary triggerTest k) true) = PMF.pure true := by
      simp only [prvSimExperiment, skipPrvSimAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      refine pmf_bind_eq_pure _ _ true fun b _ => ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, qAnd3NoTrig, hlen0, Scheme.prvView,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Option.elim_some]
        refine pmf_bind_eq_pure _ _ true fun g hg => ?_
        simp [hNoTrig k hk g hg]
      · simp only [↓reduceIte, qAnd3Trig, hlen1, Scheme.prvView,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Option.elim_some]
        refine pmf_bind_eq_pure _ _ true fun g hg => ?_
        simp [hTrig k hk g hg]
    have hsim :
        (ProbComp.eval (prvSimExperiment G_SS phiTopo k (S k)
          (skipPrvSimAdversary triggerTest k) false) true).toReal = 1 / 2 := by
      have hev1 : G_SS.ev and3Circuit [false, false, false] = [false] := by
        rw [hCirc.2 and3Circuit, evalCirc_and3Circuit false false false]; rfl
      have hev0 : G_SS.ev and3Circuit [true, true, false] = [false] := by
        rw [hCirc.2 and3Circuit, evalCirc_and3Circuit true true false]; rfl
      let μ := ProbComp.eval (S k [false] (phiTopo.phi and3Circuit))
      have hexp :
          ProbComp.eval (prvSimExperiment G_SS phiTopo k (S k)
            (skipPrvSimAdversary triggerTest k) false) =
          (PMF.uniformOfFintype Bool).bind fun b =>
            μ.map fun view => (triggerTest view.fn view.input == b) := by
        simp only [prvSimExperiment, skipPrvSimAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
        refine congrArg ((PMF.uniformOfFintype Bool).bind ·) (funext fun b => ?_)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, qAnd3NoTrig, hlen0, hev0, ProbComp.eval_bind,
            ProbComp.eval_pure, Option.elim_some]
          rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, qAnd3Trig, hlen1, hev1, ProbComp.eval_bind,
            ProbComp.eval_pure, Option.elim_some]
          rfl
      rw [hexp, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
      have hcomm :
          ((2 : ℝ≥0∞)⁻¹ * (μ.map fun view => triggerTest view.fn view.input == true) true +
           (2 : ℝ≥0∞)⁻¹ * (μ.map fun view => triggerTest view.fn view.input == false) true) =
          (2 : ℝ≥0∞)⁻¹ := by
        rw [← mul_add]
        have hsum1 :
            (μ.map fun view => triggerTest view.fn view.input == true) true +
            (μ.map fun view => triggerTest view.fn view.input == false) true = 1 := by
          have h1 : (μ.map fun view => triggerTest view.fn view.input == true) true =
              (μ.map fun view => triggerTest view.fn view.input) true := by
            simp [PMF.map_apply]
          have h0 : (μ.map fun view => triggerTest view.fn view.input == false) true =
              (μ.map fun view => triggerTest view.fn view.input) false := by
            simp [PMF.map_apply]
          have htot := (μ.map fun view => triggerTest view.fn view.input).tsum_coe
          rw [tsum_fintype, Fintype.sum_bool] at htot
          rw [h1, h0, htot]
        rw [hsum1, mul_one]
      rw [hcomm, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    apply NNReal.eq
    rw [prvSimAdvantage, Experiment.advantage, Game.coe_advantage]
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hreal, hsim,
      PMF.pure_apply_self, ENNReal.toReal_one]
    norm_num
  have hconst : Negligible (fun _ : ℕ => (1 / 2 : ℝ≥0)) := by
    refine negligible_of_eventually_le hneg ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    exact ⟨1, fun k hk => (hadv k hk).symm.le⟩
  exact not_negligible_const (by norm_num) hconst

end Papers.arxiv_2312_02514
