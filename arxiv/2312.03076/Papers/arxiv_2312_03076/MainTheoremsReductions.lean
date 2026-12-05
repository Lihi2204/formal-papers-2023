module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.YaoMinMax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority Amplification, Walsh–Fourier Tuple Reduction, and One-Round Bounds

This module proves the three auxiliary reductions used in Section 1.2 (`main.tex:204-252`):

* **Worst-case majority amplification (`adv_amp_of_pos`)**: repeating a public-coin protocol
  $m = 2k + 1$ times independently and outputting the majority bit amplifies any positive
  worst-case advantage $\kappa > 0$ to at least $1/2$ via Chebyshev's inequality (`main.tex:213`).
* **Random-subset Walsh–Fourier reduction (`sucDist_tuplePow_le_exists_xorPow`,
  `sucDistRounds_tuplePow_le_exists_xorPow`)**: converting an $n$-fold tuple protocol for $f^n$
  into an $m$-fold XOR protocol for $f^{\oplus m}$ on a coordinate subset of size $m \ge n / 4$
  (`main.tex:224-228`).
* **One-round bounds (`advDistRounds_one_xorPow_le`, `sucDistRounds_one_tuplePow_smallC_le`)**:
  direct bounds for $r = 1$ covering both $C \ge 1$ and $0 \le C < 1$ in Theorem 1.15 and
  Corollaries 4 and 5 (`main.tex:241-252`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Worst-case odd-majority amplification (`main.tex:213`) -/

section MajorityAmplification

/-- Post-compose a deterministic protocol's output with `g`. -/
def protoMapOut {X Y Z W : Type*} (g : Z → W) : Protocol X Y Z → Protocol X Y W
  | .output z => .output (g z)
  | .alice s p₀ p₁ => .alice s (protoMapOut g p₀) (protoMapOut g p₁)
  | .bob s p₀ p₁ => .bob s (protoMapOut g p₀) (protoMapOut g p₁)

@[simp] theorem protoMapOut_run {X Y Z W : Type*} (g : Z → W) (p : Protocol X Y Z) (x : X) (y : Y) :
    (protoMapOut g p).run x y = g (p.run x y) := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ => simp only [protoMapOut, Protocol.run_alice]; cases s x <;> simp [ih₀,
    ih₁]
  | bob s p₀ p₁ ih₀ ih₁ => simp only [protoMapOut, Protocol.run_bob]; cases s y <;> simp [ih₀, ih₁]

@[simp] theorem protoMapOut_depth {X Y Z W : Type*} (g : Z → W) (p : Protocol X Y Z) :
    (protoMapOut g p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [protoMapOut, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [protoMapOut, ih₀, ih₁]

theorem protoMapOut_roundsAux {X Y Z W : Type*} (g : Z → W) (p : Protocol X Y Z) :
    ∀ prev, protocolRoundsAux prev (protoMapOut g p) = protocolRoundsAux prev p := by
  induction p with
  | output _ => intro _; rfl
  | alice _ _ _ ih₀ ih₁ =>
    intro prev; cases prev with
    | none => simp [protoMapOut, ih₀, ih₁]
    | some b => cases b <;> simp [protoMapOut, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ =>
    intro prev; cases prev with
    | none => simp [protoMapOut, ih₀, ih₁]
    | some b => cases b <;> simp [protoMapOut, ih₀, ih₁]

theorem protoMapOut_rounds {X Y Z W : Type*} (g : Z → W) (p : Protocol X Y Z) :
    protocolRounds (protoMapOut g p) = protocolRounds p :=
  protoMapOut_roundsAux g p none

/-- Sequential composition of a Boolean protocol with a continuation protocol. -/
private def seqBind {X Y Z : Type*} :
    Protocol X Y Bool → (Bool → Protocol X Y Z) → Protocol X Y Z
  | .output b, cont => cont b
  | .alice s p₀ p₁, cont => .alice s (seqBind p₀ cont) (seqBind p₁ cont)
  | .bob s p₀ p₁, cont => .bob s (seqBind p₀ cont) (seqBind p₁ cont)

private theorem seqBind_run {X Y Z : Type*} (p : Protocol X Y Bool)
    (cont : Bool → Protocol X Y Z) (x : X) (y : Y) :
    (seqBind p cont).run x y = (cont (p.run x y)).run x y := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ => simp only [seqBind, Protocol.run_alice]; cases s x <;> simp [ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ => simp only [seqBind, Protocol.run_bob]; cases s y <;> simp [ih₀, ih₁]

private theorem seqBind_depth_le {X Y Z : Type*} (p : Protocol X Y Bool)
    (cont : Bool → Protocol X Y Z) {d : ℕ} (hd : ∀ b, (cont b).depth ≤ d) :
    (seqBind p cont).depth ≤ p.depth + d := by
  induction p with
  | output b => simpa [seqBind] using hd b
  | alice _ p₀ p₁ ih₀ ih₁ => simp only [seqBind, Protocol.depth_alice]; omega
  | bob _ p₀ p₁ ih₀ ih₁ => simp only [seqBind, Protocol.depth_bob]; omega

/-- Sequentially execute a list of Boolean protocols and apply `out` to the collected outputs. -/
private def seqRunList {X Y Z : Type*} :
    List (Protocol X Y Bool) → (List Bool → Z) → Protocol X Y Z
  | [], out => .output (out [])
  | p :: ps, out => seqBind p fun b => seqRunList ps fun bs => out (b :: bs)

private theorem seqRunList_run {X Y Z : Type*} (ps : List (Protocol X Y Bool))
    (out : List Bool → Z) (x : X) (y : Y) :
    (seqRunList ps out).run x y = out (ps.map fun p => p.run x y) := by
  induction ps generalizing out with
  | nil => rfl
  | cons p ps ih => simp only [seqRunList, seqBind_run, ih, List.map_cons]

private theorem seqRunList_depth_le {X Y Z : Type*} (ps : List (Protocol X Y Bool))
    (out : List Bool → Z) :
    (seqRunList ps out).depth ≤ (ps.map Protocol.depth).sum := by
  induction ps generalizing out with
  | nil => simp [seqRunList]
  | cons p ps ih =>
    simp only [seqRunList, List.map_cons, List.sum_cons]
    exact seqBind_depth_le p _ fun _ => ih _

/-- Majority vote on a list of Booleans (`true` iff strictly more than half are `true`). -/
private def majList (bs : List Bool) : Bool :=
  decide (bs.length < 2 * bs.count true)

private theorem sum_boolSign_xor_eq {m : ℕ} (v : Fin m → Bool) (b : Bool) :
    (∑ i : Fin m, boolSign (xor (v i) b)) =
      if b then (2 * ((List.ofFn v).count true : ℝ) - m)
      else ((m : ℝ) - 2 * ((List.ofFn v).count true : ℝ)) := by
  have hcnt : ((List.ofFn v).count true : ℝ) =
      ∑ i : Fin m, if v i = true then (1 : ℝ) else 0 := by
    have hnat : (List.ofFn v).count true = (Finset.univ.filter fun i : Fin m => v i =
      true).card := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
        rw [ih (fun i => v i.succ)]
        cases v 0 <;> simp
    rw [hnat, Finset.card_filter]; simp
  rw [hcnt, Finset.mul_sum]
  have hm : (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases v i <;> norm_num [boolSign_eq_ite]
  | true =>
    simp only [↓reduceIte]
    rw [hm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases v i <;> norm_num [boolSign_eq_ite]

private theorem majList_ofFn_ne_imp_sum_nonpos {k : ℕ} (v : Fin (2 * k + 1) → Bool) (b : Bool)
    (hne : majList (List.ofFn v) ≠ b) :
    ∑ i : Fin (2 * k + 1), boolSign (xor (v i) b) ≤ 0 := by
  rw [sum_boolSign_xor_eq]
  dsimp only [majList] at hne
  rw [List.length_ofFn] at hne
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : 2 * k + 1 < 2 * (List.ofFn v).count true := by
      by_contra hle; exact hne (decide_eq_false hle)
    have hreal : ((2 * k + 1 : ℕ) : ℝ) < (2 * (List.ofFn v).count true : ℕ) := by
      exact_mod_cast hgt
    push_cast at hreal ⊢; linarith
  | true =>
    simp only [↓reduceIte]
    have hle : 2 * (List.ofFn v).count true ≤ 2 * k + 1 := by
      by_contra hgt; exact hne (decide_eq_true (by omega))
    have hreal : ((2 * (List.ofFn v).count true : ℕ) : ℝ) ≤ (2 * k + 1 : ℕ) := by
      exact_mod_cast hle
    push_cast at hreal ⊢; linarith

/-- **Worst-case odd-majority amplification (`main.tex:213`)**:
For every $\kappa > 0$, there is an integer $m \ge 1$ such that whenever $C \ge 0$ and
$\mathsf{adv}(m C, f) < 1 / 2$, we have $\mathsf{adv}(C, f) \le \kappa$. -/
theorem adv_le_of_amp_lt_half {κ : ℝ} (hκ : 0 < κ) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] {C : ℝ}, 0 ≤ C →
        ∀ (f : X → Y → Bool), adv ((m : ℝ) * C) f < 1 / 2 → adv C f ≤ κ := by
  let k : ℕ := Nat.ceil (2 / (κ ^ 2))
  let m : ℕ := 2 * k + 1
  have hm_ge : 4 / (κ ^ 2) ≤ (m : ℝ) := by
    have hk : 2 / (κ ^ 2) ≤ (k : ℝ) := Nat.le_ceil _
    have h4 : 4 / (κ ^ 2) = 2 * (2 / (κ ^ 2)) := by ring
    dsimp only [m]; push_cast; linarith
  refine ⟨m, by omega, ?_⟩
  intro X Y _ _ C hC f halt
  classical
  by_cases hne : Nonempty X ∧ Nonempty Y
  swap
  · -- If `X` or `Y` is empty, the set is `Set.univ`, so `adv C f = sSup Set.univ = 0 ≤ κ`.
    have huniv : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
        ∀ x y, v ≤ protoAdvAt π f x y } = Set.univ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨PMF.pure (Protocol.output false), fun p hp => ?_, fun x y => ?_⟩
      · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
      · exact (hne ⟨⟨x⟩, ⟨y⟩⟩).elim
    simp_rw [adv_eq_sSup]
    rw [huniv, Real.sSup_univ]
    exact hκ.le
  rcases hne with ⟨⟨x₀⟩, ⟨y₀⟩⟩
  by_contra hgt
  push Not at hgt
  -- Since `κ < adv C f`, there is a public-coin protocol `π` of cost `≤ C` with pointwise
  -- advantage `≥ κ`.
  let d := ⌊C⌋₊
  have := finite_protoDepthLe X Y Bool d
  have := Fintype.ofFinite { p : Protocol X Y Bool // p.depth ≤ d }
  have hS_ne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
      ∀ x y, v ≤ protoAdvAt π f x y }.Nonempty := by
    refine ⟨-1, PMF.pure (Protocol.output false), fun p hp => ?_,
      fun x y => neg_one_le_protoAdvAt _ _ _ _⟩
    rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
  obtain ⟨v, ⟨π, hπ, hv⟩, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne hgt
  have hP : ∀ p ∈ π.support, p.depth ≤ d := fun p hp => (Nat.le_floor_iff hC).mpr (hπ p hp)
  let w : PMF { p : Protocol X Y Bool // p.depth ≤ d } := restrictPublicCoin π hP
  -- Build the `m`-fold independent majority protocol `π_maj`.
  let wPow : PMF (Fin m → { p : Protocol X Y Bool // p.depth ≤ d }) := PMF.pi fun _ => w
  let majProto : (Fin m → { p : Protocol X Y Bool // p.depth ≤ d }) → Protocol X Y Bool :=
    fun qs => seqRunList (List.ofFn fun i => (qs i).1) majList
  let π_maj : PublicCoin X Y Bool := wPow.map majProto
  have hcost_maj : PublicCoinHasCost π_maj ((m : ℝ) * C) := by
    intro p hp
    rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨qs, _, rfl⟩
    have hd_nat : (majProto qs).depth ≤ m * d := by
      refine (seqRunList_depth_le _ _).trans ?_
      rw [List.map_ofFn, List.sum_ofFn]
      calc
        ∑ i : Fin m, (qs i).1.depth ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => (qs i).2
        _ = m * d := by simp
    have hd_real : ((majProto qs).depth : ℝ) ≤ (m : ℝ) * (d : ℝ) := by exact_mod_cast hd_nat
    have hdC : (d : ℝ) ≤ C := Nat.floor_le hC
    nlinarith
  -- For every `(x, y)`, bound `π_maj.errorProb ≤ 1 / 4` by Chebyshev's inequality!
  have hmaj_adv : ∀ x y, (1 / 2 : ℝ) ≤ protoAdvAt π_maj f x y := fun x y => by
    let a : ℝ := protoAdvAt π f x y
    have ha_ge : κ ≤ a := hv_gt.le.trans (hv x y)
    have ha_pos : 0 < a := lt_of_lt_of_le hκ ha_ge
    let Z : { p : Protocol X Y Bool // p.depth ≤ d } → ℝ :=
      fun q => boolSign (xor (q.1.run x y) (f x y))
    have hEZ : ∑ q, (w q).toReal * Z q = a :=
      (protoAdvAt_eq_sum_subtype π hP f x y).symm
    have hEZ0 : ∑ q, (w q).toReal * (Z q - a) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hEZ, ← Finset.sum_mul, PMF.sum_toReal w, one_mul,
        sub_self]
    have hVar : ∑ q, (w q).toReal * (Z q - a) ^ 2 ≤ 1 := by
      have h1 : ∑ q, (w q).toReal * (Z q - a) ^ 2 = 1 - a ^ 2 := by
        have hsq : ∀ q, (w q).toReal * (Z q - a) ^ 2 =
            (w q).toReal - 2 * a * ((w q).toReal * Z q) + a ^ 2 * (w q).toReal := fun q => by
          have hz2 : Z q ^ 2 = 1 := boolSign_sq _
          calc
            (w q).toReal * (Z q - a) ^ 2
              = (w q).toReal * Z q ^ 2 - 2 * a * ((w q).toReal * Z q) + a ^ 2 * (w q).toReal := by
                ring
            _ = (w q).toReal - 2 * a * ((w q).toReal * Z q) + a ^ 2 * (w q).toReal := by
                rw [hz2, mul_one]
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          PMF.sum_toReal w, hEZ]
        ring
      rw [h1]; nlinarith [sq_nonneg a]
    -- Compute `𝔼_{qs ~ wPow}[(∑_i (Z (qs i) - a))^2] = m * Var(Z) ≤ m`.
    have hcross : ∀ i j : Fin m, i ≠ j →
        ∑ qs : Fin m → { p : Protocol X Y Bool // p.depth ≤ d },
          (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs j) - a)) = 0 := by
      intro i j hij
      let f_prod : Fin m → { p : Protocol X Y Bool // p.depth ≤ d } → ℝ := fun idx q =>
        if idx = i then (w q).toReal * (Z q - a)
        else if idx = j then (w q).toReal * (Z q - a)
        else (w q).toReal
      have hrew : ∀ qs : Fin m → { p : Protocol X Y Bool // p.depth ≤ d },
          (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs j) - a)) =
            ∏ idx : Fin m, f_prod idx (qs idx) := by
        intro qs
        rw [show (wPow qs).toReal = ∏ idx : Fin m, (w (qs idx)).toReal by
          dsimp [wPow]; rw [ENNReal.toReal_prod]]
        have hsplit : ∏ idx : Fin m, f_prod idx (qs idx) =
            (∏ idx : Fin m, (w (qs idx)).toReal) *
              ∏ idx : Fin m, (if idx = i then (Z (qs idx) - a)
                else if idx = j then (Z (qs idx) - a) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun idx _ => ?_
          dsimp only [f_prod]; split_ifs <;> ring
        rw [hsplit]; congr 1
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.prod_erase_mul (Finset.univ.erase i) _ hj_mem]
        have hrest : ∏ idx ∈ (Finset.univ.erase i).erase j,
            (if idx = i then (Z (qs idx) - a) else if idx = j then (Z (qs idx) - a) else 1) = 1 :=
          Finset.prod_eq_one fun idx hidx => by
            have h1 : idx ≠ j := (Finset.mem_erase.mp hidx).1
            have h2 : idx ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
            simp [h1, h2]
        rw [hrest, one_mul]; simp [hij.symm]; ring
      simp_rw [hrew, ← Fintype.prod_sum]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f_prod, hEZ0]
    have hdiag : ∀ i : Fin m,
        ∑ qs : Fin m → { p : Protocol X Y Bool // p.depth ≤ d },
          (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs i) - a)) ≤ 1 := fun i => by
      let f_prod : Fin m → { p : Protocol X Y Bool // p.depth ≤ d } → ℝ := fun idx q =>
        if idx = i then (w q).toReal * (Z q - a) ^ 2 else (w q).toReal
      have hrew : ∀ qs : Fin m → { p : Protocol X Y Bool // p.depth ≤ d },
          (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs i) - a)) =
            ∏ idx : Fin m, f_prod idx (qs idx) := by
        intro qs
        rw [show (wPow qs).toReal = ∏ idx : Fin m, (w (qs idx)).toReal by
          dsimp [wPow]; rw [ENNReal.toReal_prod]]
        have hsplit : ∏ idx : Fin m, f_prod idx (qs idx) =
            (∏ idx : Fin m, (w (qs idx)).toReal) *
              ∏ idx : Fin m, (if idx = i then (Z (qs idx) - a) ^ 2 else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun idx _ => ?_
          dsimp only [f_prod]; split_ifs <;> ring
        rw [hsplit]; congr 1
        rw [Finset.prod_eq_single i]
        · simp [sq]
        · intro idx _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hrew, ← Fintype.prod_sum]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ idx ∈ Finset.univ.erase i, ∑ q, f_prod idx q = 1 :=
        Finset.prod_eq_one fun idx hidx => by
          have hne : idx ≠ i := (Finset.mem_erase.mp hidx).1
          simp [f_prod, hne, PMF.sum_toReal w]
      rw [hrest, one_mul]; simpa [f_prod] using hVar
    have hEsq : ∑ qs : Fin m → { p : Protocol X Y Bool // p.depth ≤ d },
        (wPow qs).toReal * (∑ i : Fin m, (Z (qs i) - a)) ^ 2 ≤ (m : ℝ) := by
      have hexp : ∀ qs, (wPow qs).toReal * (∑ i : Fin m, (Z (qs i) - a)) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs j) - a)) :=
            fun qs => by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc
        ∑ i : Fin m, ∑ qs, ∑ j : Fin m, (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs j) - a))
          = ∑ i : Fin m, ∑ j : Fin m, ∑ qs, (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs j) -
            a)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ qs, (wPow qs).toReal * ((Z (qs i) - a) * (Z (qs i) - a)) := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_eq_single i (fun j _ hij => hcross i j hij.symm)
                (fun hm => absurd (Finset.mem_univ _) hm)
        _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
        _ = (m : ℝ) := by simp
    -- Markov inequality on `(∑_i (Z (qs i) - a))^2 ≥ (m * a)^2` when majority errs.
    have herr_eq : π_maj.errorProb (fun u v z => f u v = z) x y =
        ∑ qs : Fin m → { p : Protocol X Y Bool // p.depth ≤ d },
          if f x y ≠ majList (List.ofFn fun i => (qs i).1.run x y) then (wPow qs).toReal
          else 0 := by
      simp only [π_maj, PublicCoin.errorProb, PMF.errorProb, pmf_toOuterMeasure_map,
        PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun qs _ => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, majProto, seqRunList_run, List.map_ofFn,
        Function.comp_def, ne_eq]
    have herr_le : π_maj.errorProb (fun u v z => f u v = z) x y ≤ 1 / 4 := by
      have hma_pos : 0 < (m : ℝ) * a := by positivity
      have hmarkov : ((m : ℝ) * a) ^ 2 * π_maj.errorProb (fun u v z => f u v =
        z) x y ≤ (m : ℝ) := by
        rw [herr_eq, Finset.mul_sum]
        refine (Finset.sum_le_sum fun qs _ => ?_).trans hEsq
        split_ifs with hne
        · have hsum_le : ∑ i : Fin m, Z (qs i) ≤ 0 :=
            majList_ofFn_ne_imp_sum_nonpos (fun i => (qs i).1.run x y) (f x y) (Ne.symm hne)
          have hdiff : ∑ i : Fin m, (Z (qs i) - a) ≤ -((m : ℝ) * a) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            linarith
          have hsq : ((m : ℝ) * a) ^ 2 ≤ (∑ i : Fin m, (Z (qs i) - a)) ^ 2 := by nlinarith
          exact (mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg).trans_eq' (by ring)
        · rw [mul_zero]; positivity
      have h1 : π_maj.errorProb (fun u v z => f u v = z) x y ≤ 1 / ((m : ℝ) * a ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hpos_m : (0 : ℝ) < m := by positivity
        nlinarith
      have h2 : 4 ≤ (m : ℝ) * a ^ 2 := by
        have h4 : 4 ≤ (m : ℝ) * κ ^ 2 := (div_le_iff₀ (by positivity)).mp hm_ge
        have hκa : κ ^ 2 ≤ a ^ 2 := by nlinarith
        nlinarith
      calc
        π_maj.errorProb (fun u v z => f u v = z) x y ≤ 1 / ((m : ℝ) * a ^ 2) := h1
        _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2
    simp_rw [protoAdvAt_eq_sub]
    linarith
  have h12_le : (1 / 2 : ℝ) ≤ adv ((m : ℝ) * C) f := by
    refine le_csSup ?_ ⟨π_maj, hcost_maj, hmaj_adv⟩
    refine ⟨1, ?_⟩
    rintro v ⟨π', _, hv'⟩
    exact (hv' x₀ y₀).trans (protoAdvAt_le_one π' f x₀ y₀)
  linarith

end MajorityAmplification

/-! ### Random-subset Walsh–Fourier reduction (`main.tex:224-228`) -/

section WalshReduction

/-- Exact Walsh–Fourier indicator identity (`main.tex:226`):
$\mathbb{E}_{S \subseteq [n]}[\prod_{i \in S} (-1)^{a_i \oplus b_i}] = \mathbf{1}_{a = b}$. -/
theorem walsh_indicator_eq {n : ℕ} (a b : Fin n → Bool) :
    (1 / (2 : ℝ) ^ n) * ∑ S : Fin n → Bool,
      ∏ i : Fin n, (if S i then boolSign (xor (a i) (b i)) else 1) =
    if a = b then 1 else 0 := by
  have hprod : ∑ S : Fin n → Bool, ∏ i : Fin n, (if S i then boolSign (xor (a i) (b i)) else 1) =
      ∏ i : Fin n, (1 + boolSign (xor (a i) (b i))) := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (c : Bool) =>
      if c then boolSign (xor (a i) (b i)) else 1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp [add_comm]
  rw [hprod]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hfac : ∀ i : Fin n, (1 + boolSign (xor (a i) (a i))) = 2 := fun i => by
      cases a i <;> norm_num [boolSign_eq_ite]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    field_simp [hne]
  · simp only [hab, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ b i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have h0 : (1 + boolSign (xor (a i₀) (b i₀))) = 0 := by
      cases h1 : a i₀ <;> cases h2 : b i₀ <;> simp [h1, h2] at hi₀ <;> norm_num [boolSign_eq_ite]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]

/-- Exponential tail bound for a uniformly random subset $S \subseteq [n]$ having size $< n / 4$:
$\Pr_S[4 |S| < n] \le \exp(-n / 16)$. -/
theorem random_subset_small_le_exp (n : ℕ) :
    (1 / (2 : ℝ) ^ n) * ((Finset.univ.filter fun S : Fin n → Bool =>
        4 * (Finset.univ.filter fun i : Fin n => S i = true).card < n).card : ℝ) ≤
      Real.exp (-(n : ℝ) / 16) := by
  -- Use Chernoff tilt `λ = 1/2`: `1_{4|S| < n} ≤ 2^{n/4} * (1/2)^{|S|}`.
  have hbase : (2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ) ≤ Real.exp (-1 / 16 : ℝ) := by
    have hpow4_lhs : ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ)) ^ (4 : ℕ) = 162 / 256 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpow4_rhs : (Real.exp (-1 / 16 : ℝ)) ^ (4 : ℕ) = Real.exp (-1 / 4 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hexp_lb : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
    have hpow_le : ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ)) ^ (4 : ℕ) ≤
        (Real.exp (-1 / 16 : ℝ)) ^ (4 : ℕ) := by
      rw [hpow4_lhs, hpow4_rhs]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.exp_nonneg _) hpow_le
  have hsum_tilt : ∑ S : Fin n → Bool, ((1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin n =>
      S i = true).card) = (3 / 2 : ℝ) ^ n := by
    have hrew : ∀ S : Fin n → Bool,
        ((1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin n => S i = true).card) =
          ∏ i : Fin n, (if S i = true then (1 / 2 : ℝ) else 1) := fun S => by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b = true then (1 / 2 : ℝ) else 1)]
    have hfac : (∑ b : Bool, if b = true then (1 / 2 : ℝ) else 1) = 3 / 2 := by
      rw [Fintype.sum_bool]; norm_num
    simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_le : ((Finset.univ.filter fun S : Fin n → Bool =>
      4 * (Finset.univ.filter fun i : Fin n => S i = true).card < n).card : ℝ) ≤
      ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n * (3 / 2 : ℝ) ^ n := by
    rw [← hsum_tilt, Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with hlt
    · push_cast
      set k := (Finset.univ.filter fun i : Fin n => S i = true).card
      have hk_le : (k : ℝ) ≤ (n : ℝ) / 4 := by
        have : (4 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
        linarith
      have h1 : (2 : ℝ) ^ (k : ℝ) ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) n, ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      calc
        (1 : ℝ) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := h2
        _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
    · push_cast; positivity
  calc
    (1 / (2 : ℝ) ^ n) * ((Finset.univ.filter fun S : Fin n → Bool =>
        4 * (Finset.univ.filter fun i : Fin n => S i = true).card < n).card : ℝ)
      ≤ (1 / (2 : ℝ) ^ n) * (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n * (3 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ)) ^ n := by
        rw [one_div, ← inv_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (Real.exp (-1 / 16 : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hbase n
    _ = Real.exp (-(n : ℝ) / 16) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Shared coordinate-subset reduction: given a subset `S : Fin n → Bool` of size `m`, any
public-coin protocol `π` on `Fin n → X` and `Fin n → Y` outputting `Fin n → Bool` has its
`S`-XOR advantage bounded by any uniform bound `B` valid for depth- and round-preserving
coordinate restrictions of `π`. -/
private theorem subset_xor_adv_le_of_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X → Y → Bool) {n : ℕ} (S : Fin n → Bool)
    (T B : ℝ) (π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool))
    (hcost : PublicCoinHasCost π T)
    (hB : ∀ π_red : PublicCoin (Fin (Finset.univ.filter fun i : Fin n => S i = true).card → X)
        (Fin (Finset.univ.filter fun i : Fin n => S i = true).card → Y) Bool,
      (∀ p ∈ π_red.support, ∃ proto ∈ π.support,
        p.depth ≤ proto.depth ∧ protocolRounds p ≤ protocolRounds proto) →
      protoAdvDist π_red (prodDistPow μ (Finset.univ.filter fun i : Fin n => S i = true).card)
        (xorPow f (Finset.univ.filter fun i : Fin n => S i = true).card) ≤ B) :
    (∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
      ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
        (π proto).toReal * ∏ i : Fin n,
          (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
      B := by
  classical
  let m := (Finset.univ.filter fun i : Fin n => S i = true).card
  let mC := (Finset.univ.filter fun i : Fin n => S i = false).card
  let eIn : Fin m ≃ { i : Fin n // S i = true } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])).symm
  let eOut : Fin mC ≃ { i : Fin n // S i = false } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])).symm
  let eSplit : Fin n ≃ Fin m ⊕ Fin mC :=
    { toFun := fun i =>
        if hi : S i = true then Sum.inl (eIn.symm ⟨i, hi⟩)
        else Sum.inr (eOut.symm ⟨i, Bool.eq_false_iff.mpr hi⟩)
      invFun := Sum.elim (fun j => (eIn j).1) (fun j => (eOut j).1)
      left_inv := fun i => by by_cases hi : S i = true <;> simp [hi]
      right_inv := fun s => by
        cases s with
        | inl j => simp [(eIn j).2]
        | inr j => simp [(eOut j).2] }
  let combineX : (Fin m → X) → (Fin mC → X) → (Fin n → X) := fun xS xC i =>
    Sum.elim xS xC (eSplit i)
  let combineY : (Fin m → Y) → (Fin mC → Y) → (Fin n → Y) := fun yS yC i =>
    Sum.elim yS yC (eSplit i)
  let eComb : ((Fin m → X) × (Fin m → Y)) × ((Fin mC → X) × (Fin mC → Y)) ≃
      (Fin n → X) × (Fin n → Y) :=
    { toFun := fun p => (combineX p.1.1 p.2.1, combineY p.1.2 p.2.2)
      invFun := fun xy => ((fun j => xy.1 (eIn j).1, fun j => xy.2 (eIn j).1),
        (fun j => xy.1 (eOut j).1, fun j => xy.2 (eOut j).1))
      left_inv := fun ⟨⟨xS, yS⟩, ⟨xC, yC⟩⟩ => by
        ext j <;> simp [combineX, combineY, eSplit, (eIn _).2, (eOut _).2]
      right_inv := fun ⟨x, y⟩ => by
        ext i
        · dsimp [combineX, eSplit]; split_ifs <;> simp
        · dsimp [combineY, eSplit]; split_ifs <;> simp }
  let xorOut : (Fin n → Bool) → Bool := fun v =>
    (List.ofFn fun j : Fin m => v (eIn j).1).foldl xor false
  have hprod_split : ∀ (xyS : (Fin m → X) × (Fin m → Y)) (xyC : (Fin mC → X) × (Fin mC → Y)),
      (prodDistPow μ n (eComb (xyS, xyC))).toReal =
        (prodDistPow μ m xyS).toReal * (prodDistPow μ mC xyC).toReal := fun xyS xyC => by
    rw [prodDistPow_apply_toReal, prodDistPow_apply_toReal, prodDistPow_apply_toReal,
      ← eSplit.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [eComb, combineX, combineY, eSplit, (eIn j).2]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [eComb, combineX, combineY, eSplit, (eOut j).2]
  have hsign_split : ∀ (proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool))
      (xyS : (Fin m → X) × (Fin m → Y)) (xyC : (Fin mC → X) × (Fin mC → Y)),
      (∏ i : Fin n, if S i then boolSign (xor (proto.run (combineX xyS.1 xyC.1)
          (combineY xyS.2 xyC.2) i) (f (combineX xyS.1 xyC.1 i) (combineY xyS.2 xyC.2 i))) else 1) =
        boolSign (xor (xorOut (proto.run (combineX xyS.1 xyC.1) (combineY xyS.2 xyC.2)))
          (xorPow f m xyS.1 xyS.2)) := fun proto xyS xyC => by
    rw [← eSplit.symm.prod_comp, Fintype.prod_sum_type]
    have hout1 : (∏ j : Fin mC, if S (eSplit.symm (Sum.inr j)) then
        boolSign (xor (proto.run (combineX xyS.1 xyC.1) (combineY xyS.2 xyC.2)
          (eSplit.symm (Sum.inr j)))
          (f (combineX xyS.1 xyC.1 (eSplit.symm (Sum.inr j)))
            (combineY xyS.2 xyC.2 (eSplit.symm (Sum.inr j))))) else 1) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [eSplit, (eOut j).2]
    dsimp only [xorOut]
    rw [hout1, mul_one, boolSign_xor, boolSign_foldl_xor, boolSign_false, one_mul,
      List.map_ofFn, List.prod_ofFn, boolSign_xorPow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [eSplit, combineX, combineY, (eIn j).2, boolSign_xor]
  obtain ⟨p0, hp0⟩ := π.support_nonempty
  have hT0 : 0 ≤ T := (Nat.cast_nonneg p0.depth).trans (hcost p0 hp0)
  let d := ⌊T⌋₊
  have hP : ∀ p ∈ π.support, p.depth ≤ d := fun p hp => (Nat.le_floor_iff hT0).mpr (hcost p hp)
  have := finite_protoDepthLe (Fin n → X) (Fin n → Y) (Fin n → Bool) d
  have := Fintype.ofFinite { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d }
  let w := restrictPublicCoin π hP
  have htsum_eq : ∀ xy : (Fin n → X) × (Fin n → Y),
      (∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
        (π proto).toReal * ∏ i : Fin n,
          (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) =
      ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
        (w q).toReal * ∏ i : Fin n,
          (if S i then boolSign (xor (q.1.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1) := by
    intro xy
    rw [← tsum_subtype_eq_of_support_subset (s := { p | p.depth ≤ d })]
    · exact tsum_fintype _
    · intro p hp
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      exact hP p ((pmf_toReal_pos_iff π p).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp.1)))
  simp_rw [htsum_eq]
  rw [← eComb.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hbound_xyC : ∀ xyC : (Fin mC → X) × (Fin mC → Y),
      (∑ xyS : (Fin m → X) × (Fin m → Y), (prodDistPow μ m xyS).toReal *
        ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
          (w q).toReal * boolSign (xor (xorOut (q.1.run (combineX xyS.1 xyC.1)
            (combineY xyS.2 xyC.2))) (xorPow f m xyS.1 xyS.2))) ≤ B := fun xyC => by
    let red : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) →
        Protocol (Fin m → X) (Fin m → Y) Bool := fun proto =>
      protoMapOut xorOut (proto.comap (fun xS => combineX xS xyC.1) (fun yS => combineY yS xyC.2))
    let π_red : PublicCoin (Fin m → X) (Fin m → Y) Bool := π.map red
    have hpres : ∀ p ∈ π_red.support, ∃ proto ∈ π.support,
        p.depth ≤ proto.depth ∧ protocolRounds p ≤ protocolRounds proto := by
      intro p hp
      rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨proto, hproto, rfl⟩
      refine ⟨proto, hproto, by simp [red], ?_⟩
      rw [show protocolRounds (red proto) = protocolRounds proto by
        dsimp [red]; rw [protoMapOut_rounds, protocolRounds_comap]]
    have heq_adv : protoAdvDist π_red (prodDistPow μ m) (xorPow f m) =
        ∑ xyS : (Fin m → X) × (Fin m → Y), (prodDistPow μ m xyS).toReal *
          ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
            (w q).toReal * boolSign (xor (xorOut (q.1.run (combineX xyS.1 xyC.1)
              (combineY xyS.2 xyC.2))) (xorPow f m xyS.1 xyS.2)) := by
      simp_rw [protoAdvDist_eq_sum]
      refine Finset.sum_congr rfl fun xyS _ => ?_
      congr 1
      have hmap_w : w.map (fun q => red q.1) = π_red := by
        ext p
        simp only [π_red, PMF.map_apply]
        rw [← tsum_subtype_eq_of_support_subset
          (s := { r : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) | r.depth ≤ d })]
        · rfl
        · intro proto hproto
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hproto
          exact hP proto ((PMF.mem_support_iff π proto).mpr hproto.2)
      have herr_red : π_red.errorProb (fun a b z => xorPow f m a b = z) xyS.1 xyS.2 =
          ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
            (w q).toReal * (if xorPow f m xyS.1 xyS.2 =
              (red q.1).run xyS.1 xyS.2 then 0 else 1) := by
        rw [← hmap_w, PublicCoin.errorProb, PMF.errorProb, pmf_toOuterMeasure_map,
          PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        by_cases h : xorPow f m xyS.1 xyS.2 = (red q.1).run xyS.1 xyS.2 <;> simp [h]
      simp_rw [protoAdvAt_eq_sub]
      rw [herr_red, Finset.mul_sum]
      have h1 : (1 : ℝ) = ∑ q, (w q).toReal := (PMF.sum_toReal w).symm
      conv_lhs => arg 1; rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hrun : (red q.1).run xyS.1 xyS.2 =
          xorOut (q.1.run (combineX xyS.1 xyC.1) (combineY xyS.2 xyC.2)) := by
        simp [red]
      rw [hrun, boolSign_eq_two_mul_indicator_sub_one]
      by_cases h : xorOut (q.1.run (combineX xyS.1 xyC.1) (combineY xyS.2 xyC.2)) =
          xorPow f m xyS.1 xyS.2
      · rw [h]; simp; ring
      · have h' : ¬(xorPow f m xyS.1 xyS.2 =
            xorOut (q.1.run (combineX xyS.1 xyC.1) (combineY xyS.2 xyC.2))) := Ne.symm h
        simp only [h, h', ↓reduceIte]; ring
    rw [← heq_adv]
    exact hB π_red hpres
  calc
    ∑ xyC : (Fin mC → X) × (Fin mC → Y), ∑ xyS : (Fin m → X) × (Fin m → Y),
        (prodDistPow μ n (eComb (xyS, xyC))).toReal *
          ∑ q, (w q).toReal * ∏ i : Fin n, (if S i then boolSign (xor (q.1.run (eComb (xyS, xyC)).1
            (eComb (xyS, xyC)).2 i) (f ((eComb (xyS, xyC)).1 i) ((eComb (xyS, xyC)).2 i))) else 1)
      = ∑ xyC : (Fin mC → X) × (Fin mC → Y), (prodDistPow μ mC xyC).toReal *
          ∑ xyS : (Fin m → X) × (Fin m → Y), (prodDistPow μ m xyS).toReal *
            ∑ q, (w q).toReal * boolSign (xor (xorOut (q.1.run (combineX xyS.1 xyC.1)
              (combineY xyS.2 xyC.2))) (xorPow f m xyS.1 xyS.2)) := by
        refine Finset.sum_congr rfl fun xyC _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xyS _ => ?_
        rw [hprod_split xyS xyC, mul_comm (prodDistPow μ m xyS).toReal, mul_assoc]
        congr 2
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [show eComb (xyS, xyC) = (combineX xyS.1 xyC.1, combineY xyS.2 xyC.2) from rfl,
          hsign_split q.1 xyS xyC]
    _ ≤ ∑ xyC : (Fin mC → X) × (Fin mC → Y), (prodDistPow μ mC xyC).toReal * B :=
        Finset.sum_le_sum fun xyC _ => mul_le_mul_of_nonneg_left (hbound_xyC xyC)
          ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Coordinate-subset reduction: given a subset `S : Fin n → Bool` of size `m`, any public-coin
protocol `π` on `Fin n → X` and `Fin n → Y` outputting `Fin n → Bool` has its `S`-XOR advantage
bounded by `advDist (prodDistPow μ m) T (xorPow f m)` (and similarly for bounded rounds). -/
private theorem subset_xor_adv_le {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X → Y → Bool) {n : ℕ} (S : Fin n → Bool)
    (T : ℝ) (π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool))
    (hcost : PublicCoinHasCost π T) :
    let m := (Finset.univ.filter fun i : Fin n => S i = true).card
    (∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
      ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
        (π proto).toReal * ∏ i : Fin n,
          (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
      advDist (prodDistPow μ m) T (xorPow f m) :=
  subset_xor_adv_le_of_bound μ f S T _ π hcost fun π_red hpres =>
    protoAdvDist_le_advDist fun p hp => by
      obtain ⟨proto, hproto, hd, _⟩ := hpres p hp
      exact (Nat.cast_le.mpr hd).trans (hcost proto hproto)

/-- Bounded-round version of `subset_xor_adv_le`. -/
private theorem subset_xor_advRounds_le {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X → Y → Bool) {n r : ℕ} (S : Fin n → Bool)
    (T : ℝ) (π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool))
    (hcost : PublicCoinHasCostRounds π T r) :
    let m := (Finset.univ.filter fun i : Fin n => S i = true).card
    (∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
      ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
        (π proto).toReal * ∏ i : Fin n,
          (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
      advDistRounds r (prodDistPow μ m) T (xorPow f m) :=
  subset_xor_adv_le_of_bound μ f S T _ π hcost.1 fun π_red hpres =>
    protoAdvDist_le_advDistRounds ⟨fun p hp => by
      obtain ⟨proto, hproto, hd, _⟩ := hpres p hp
      exact (Nat.cast_le.mpr hd).trans (hcost.1 proto hproto), fun p hp => by
      obtain ⟨proto, hproto, _, hr⟩ := hpres p hp
      exact hr.trans (hcost.2 proto hproto)⟩

private theorem protoSuccessDist_tuplePow_le_of_subset_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {n : ℕ} {T B : ℝ} (hT : 0 ≤ T)
    (hB : 0 ≤ B) (π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool))
    (hcost : PublicCoinHasCost π T)
    (hlarge : ∀ S : Fin n → Bool,
      n ≤ 4 * (Finset.univ.filter fun i : Fin n => S i = true).card →
      (∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
        ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
          (π proto).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
        B) :
    protoSuccessDist π (prodDistPow μ n) (tuplePow f n) ≤ Real.exp (-(n : ℝ) / 16) + B := by
  classical
  let d := ⌊T⌋₊
  have hP : ∀ p ∈ π.support, p.depth ≤ d := fun p hp => (Nat.le_floor_iff hT).mpr (hcost p hp)
  have := finite_protoDepthLe (Fin n → X) (Fin n → Y) (Fin n → Bool) d
  have := Fintype.ofFinite { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d }
  let w := restrictPublicCoin π hP
  have havg : protoSuccessDist π (prodDistPow μ n) (tuplePow f n) =
      (1 / (2 : ℝ) ^ n) * ∑ S : Fin n → Bool,
        ∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
          ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
            (π proto).toReal * ∏ i : Fin n,
              (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)
                := by
    have htsum_eq : ∀ (S : Fin n → Bool) (xy : (Fin n → X) × (Fin n → Y)),
        (∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
          (π proto).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) =
        ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
          (w q).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (q.1.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1) := by
      intro S xy
      rw [← tsum_subtype_eq_of_support_subset (s := { p | p.depth ≤ d })]
      · exact tsum_fintype _
      · intro p hp
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
        exact hP p ((pmf_toReal_pos_iff π p).mp
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp.1)))
    simp_rw [htsum_eq]
    simp_rw [protoSuccessDist_eq_sum]
    simp_rw [protoSuccessAt_eq_sum_subtype π hP, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    trans ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
        ∑ S : Fin n → Bool, (1 / (2 : ℝ) ^ n) * ((prodDistPow μ n xy).toReal *
          ((w q).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (q.1.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)))
    · refine Finset.sum_congr rfl fun q _ => ?_
      have hind : @ite ℝ (tuplePow f n xy.1 xy.2 = q.1.run xy.1 xy.2)
          (Classical.propDecidable _) 1 0 =
          if q.1.run xy.1 xy.2 = tuplePow f n xy.1 xy.2 then (1 : ℝ) else 0 := by
        by_cases h : q.1.run xy.1 xy.2 = tuplePow f n xy.1 xy.2
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hind, ← walsh_indicator_eq (q.1.run xy.1 xy.2) (tuplePow f n xy.1 xy.2)]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by dsimp [tuplePow_apply]; ring
    · exact Finset.sum_comm
  rw [havg]
  let small := Finset.univ.filter fun S : Fin n → Bool =>
    4 * (Finset.univ.filter fun i : Fin n => S i = true).card < n
  let large := Finset.univ.filter fun S : Fin n → Bool =>
    ¬(4 * (Finset.univ.filter fun i : Fin n => S i = true).card < n)
  have hterm_le_one : ∀ S : Fin n → Bool,
      (∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
        ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
          (π proto).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
              1 := by
    intro S
    have htsum_le : ∀ xy : (Fin n → X) × (Fin n → Y),
        (∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
          (π proto).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
              1 := by
      intro xy
      rw [← tsum_subtype_eq_of_support_subset (s := { p | p.depth ≤ d })]
      · rw [tsum_fintype]
        calc
          _ ≤ ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
                (w q).toReal * 1 := by
            refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            calc
              ∏ i : Fin n,
                (if S i then boolSign (xor (q.1.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)
                ≤ |∏ i : Fin n, (if S i then boolSign (xor (q.1.run xy.1 xy.2 i)
                    (f (xy.1 i) (xy.2 i))) else 1)| := le_abs_self _
              _ = ∏ i : Fin n, |if S i then boolSign (xor (q.1.run xy.1 xy.2 i)
                    (f (xy.1 i) (xy.2 i))) else 1| := Finset.abs_prod _ _
              _ = 1 := Finset.prod_eq_one fun i _ => by cases S i <;> simp [abs_boolSign]
          _ = 1 := by simp [PMF.sum_toReal w]
      · intro p hp
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
        exact hP p ((pmf_toReal_pos_iff π p).mp
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp.1)))
    exact (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (htsum_le xy)
      ENNReal.toReal_nonneg).trans (le_of_eq (by simp [PMF.sum_toReal]))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Fin n → Bool => 4 * (Finset.univ.filter fun i : Fin n => S i = true).card < n),
    mul_add]
  have h1 : (1 / (2 : ℝ) ^ n) * ∑ S ∈ small,
      (∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
        ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
          (π proto).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
      Real.exp (-(n : ℝ) / 16) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => hterm_le_one S)
      (by positivity)).trans ?_
    simpa [small] using random_subset_small_le_exp n
  have h2 : (1 / (2 : ℝ) ^ n) * ∑ S ∈ large,
      (∑ xy : (Fin n → X) × (Fin n → Y), (prodDistPow μ n xy).toReal *
        ∑' proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
          (π proto).toReal * ∏ i : Fin n,
            (if S i then boolSign (xor (proto.run xy.1 xy.2 i) (f (xy.1 i) (xy.2 i))) else 1)) ≤
              B := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS =>
      hlarge S (by have := (Finset.mem_filter.mp hS).2; omega)) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (large.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have : large.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    calc
      (1 / (2 : ℝ) ^ n) * ((large.card : ℝ) * B)
        ≤ (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hB) (by positivity)
      _ = B := by
          have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hne]
  exact add_le_add h1 h2

/-- **Random-subset tuple-to-XOR reduction (`main.tex:224-228`)**:
If every $m$-fold XOR with $n \le 4 m$ and $m \le n$ has $\mathsf{adv}_{\mu^m}(T, f^{\oplus m})
\le B$ (with $B \ge 0$), then $\mathsf{suc}_{\mu^n}(T, f^n) \le \exp(-n / 16) + B$. -/
theorem sucDist_tuplePow_le_of_xorPow {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {n : ℕ} (hn : 0 < n) {T B : ℝ} (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hxor : ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 4 * m →
      advDist (prodDistPow μ m) T (xorPow f m) ≤ B) :
    sucDist (prodDistPow μ n) T (tuplePow f n) ≤ Real.exp (-(n : ℝ) / 16) + B := by
  have hne : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool),
      PublicCoinHasCost π T ∧
        v = protoSuccessDist π (prodDistPow μ n) (tuplePow f n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output (fun _ => false)), fun p hp => ?_, rfl⟩
    rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT
  refine csSup_le hne ?_
  rintro v ⟨π, hcost, rfl⟩
  refine protoSuccessDist_tuplePow_le_of_subset_bound hT hB π hcost fun S hge => ?_
  have hm_pos : 0 < (Finset.univ.filter fun i : Fin n => S i = true).card := by omega
  have hm_le : (Finset.univ.filter fun i : Fin n => S i = true).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => S i = true)
  exact (subset_xor_adv_le μ f S T π hcost).trans (hxor _ hm_pos hm_le hge)

/-- Bounded-round version of `sucDist_tuplePow_le_of_xorPow` (`main.tex:247-252`). -/
theorem sucDistRounds_tuplePow_le_of_xorPow {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {n r : ℕ} (hn : 0 < n) {T B : ℝ} (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hxor : ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 4 * m →
      advDistRounds r (prodDistPow μ m) T (xorPow f m) ≤ B) :
    sucDistRounds r (prodDistPow μ n) T (tuplePow f n) ≤ Real.exp (-(n : ℝ) / 16) + B := by
  have hne : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool),
      PublicCoinHasCostRounds π T r ∧
        v = protoSuccessDist π (prodDistPow μ n) (tuplePow f n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output (fun _ => false)), ⟨fun p hp => ?_, fun p hp => ?_⟩, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
  refine csSup_le hne ?_
  rintro v ⟨π, hcost, rfl⟩
  refine protoSuccessDist_tuplePow_le_of_subset_bound hT hB π hcost.1 fun S hge => ?_
  have hm_pos : 0 < (Finset.univ.filter fun i : Fin n => S i = true).card := by omega
  have hm_le : (Finset.univ.filter fun i : Fin n => S i = true).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => S i = true)
  exact (subset_xor_advRounds_le μ f S T π hcost).trans (hxor _ hm_pos hm_le hge)

end WalshReduction

/-! ### One-round (`r = 1`) XOR and tuple bounds -/

section OneRoundBounds

private theorem rounds_le_one_indep {X Y Z : Type*} (p : Protocol X Y Z) (hr : protocolRounds p ≤
    1) :
    (∀ x y₁ y₂, p.run x y₁ = p.run x y₂) ∨ (∀ x₁ x₂ y, p.run x₁ y = p.run x₂ y) := by
  have hA : ∀ q : Protocol X Y Z, protocolRoundsAux (some false) q = 0 →
      ∀ x y₁ y₂, q.run x y₁ = q.run x y₂ := by
    intro q; induction q with
    | output _ => intro _ _ _ _; rfl
    | alice s p₀ p₁ ih₀ ih₁ =>
      intro h0 x y₁ y₂
      simp only [protocolRoundsAux_alice_false] at h0
      simp only [Protocol.run_alice]
      cases s x
      · exact ih₀ (by omega) x y₁ y₂
      · exact ih₁ (by omega) x y₁ y₂
    | bob _ _ _ _ _ => intro h0; simp  at h0
  have hB : ∀ q : Protocol X Y Z, protocolRoundsAux (some true) q = 0 →
      ∀ x₁ x₂ y, q.run x₁ y = q.run x₂ y := by
    intro q; induction q with
    | output _ => intro _ _ _ _; rfl
    | bob s p₀ p₁ ih₀ ih₁ =>
      intro h0 x₁ x₂ y
      simp only [protocolRoundsAux_bob_true] at h0
      simp only [Protocol.run_bob]
      cases s y
      · exact ih₀ (by omega) x₁ x₂ y
      · exact ih₁ (by omega) x₁ x₂ y
    | alice _ _ _ _ _ => intro h0; simp  at h0
  cases p with
  | output _ => left; intro _ _ _; rfl
  | alice s p₀ p₁ =>
    left; simp only [protocolRounds_eq_aux, protocolRoundsAux_alice_none] at hr
    intro x y₁ y₂; simp only [Protocol.run_alice]
    cases s x
    · exact hA p₀ (by omega) x y₁ y₂
    · exact hA p₁ (by omega) x y₁ y₂
  | bob s p₀ p₁ =>
    right; simp only [protocolRounds_eq_aux, protocolRoundsAux_bob_none] at hr
    intro x₁ x₂ y; simp only [Protocol.run_bob]
    cases s y
    · exact hB p₀ (by omega) x₁ x₂ y
    · exact hB p₁ (by omega) x₁ x₂ y

/-- **One-round XOR bound**: for $C \ge 1$ and $T \ge 0$, if $\mathsf{adv}^1_\mu(C, f) \le \eta$,
then $\mathsf{adv}^1_{\mu^n}(T, f^{\oplus n}) \le \eta^n$. -/
theorem advDistRounds_one_xorPow_le {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {μ : PMF (X × Y)} {f : X → Y → Bool}
    {C T η : ℝ} (hC : 1 ≤ C) (hT : 0 ≤ T)
    (hadv : advDistRounds 1 μ C f ≤ η) (n : ℕ) :
    advDistRounds 1 (prodDistPow μ n) T (xorPow f n) ≤ η ^ n := by
  classical
  -- Step 1: 1-bit Alice and Bob protocols show both `𝔼_x |𝔼_{y|x}[(-1)^f]| ≤ η` and
  -- `𝔼_y |𝔼_{x|y}[(-1)^f]| ≤ η`.
  have hA_le : ∑ x : X, |∑ y : Y, (μ (x, y)).toReal * boolSign (f x y)| ≤ η := by
    let pA : Protocol X Y Bool := Protocol.alice
      (fun x => decide (∑ y : Y, (μ (x, y)).toReal * boolSign (f x y) < 0))
      (Protocol.output false) (Protocol.output true)
    have hcostA : PublicCoinHasCostRounds (PMF.pure pA) C 1 := by
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rw [PMF.mem_support_pure_iff] at hp; subst hp
        simpa [pA] using hC
      · rw [PMF.mem_support_pure_iff] at hp; subst hp
        simp [pA, protocolRounds_eq_aux]
    have hvalA : protoAdvDist (PMF.pure pA) μ f =
        ∑ x : X, |∑ y : Y, (μ (x, y)).toReal * boolSign (f x y)| := by
      rw [protoAdvDist_pure, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hrun : ∀ y, pA.run x y = decide (∑ y' : Y, (μ (x, y')).toReal * boolSign (f x y') < 0) :=
        fun _ => by dsimp [pA]; cases decide (∑ y' : Y, (μ (x,
          y')).toReal * boolSign (f x y') < 0) <;> rfl
      simp_rw [hrun, boolSign_xor]
      rw [show (∑ y : Y, (μ (x, y)).toReal *
          (boolSign (decide (∑ y' : Y, (μ (x, y')).toReal * boolSign (f x y') < 0)) *
            boolSign (f x y))) =
          boolSign (decide (∑ y' : Y, (μ (x, y')).toReal * boolSign (f x y') < 0)) *
            ∑ y : Y, (μ (x, y)).toReal * boolSign (f x y) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring]
      by_cases hneg : ∑ y : Y, (μ (x, y)).toReal * boolSign (f x y) < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    exact hvalA ▸ (protoAdvDist_le_advDistRounds hcostA).trans hadv
  have hB_le : ∑ y : Y, |∑ x : X, (μ (x, y)).toReal * boolSign (f x y)| ≤ η := by
    let pB : Protocol X Y Bool := Protocol.bob
      (fun y => decide (∑ x : X, (μ (x, y)).toReal * boolSign (f x y) < 0))
      (Protocol.output false) (Protocol.output true)
    have hcostB : PublicCoinHasCostRounds (PMF.pure pB) C 1 := by
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rw [PMF.mem_support_pure_iff] at hp; subst hp
        simpa [pB] using hC
      · rw [PMF.mem_support_pure_iff] at hp; subst hp
        simp [pB, protocolRounds_eq_aux]
    have hvalB : protoAdvDist (PMF.pure pB) μ f =
        ∑ y : Y, |∑ x : X, (μ (x, y)).toReal * boolSign (f x y)| := by
      rw [protoAdvDist_pure, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hrun : ∀ x, pB.run x y = decide (∑ x' : X, (μ (x', y)).toReal * boolSign (f x' y) < 0) :=
        fun _ => by dsimp [pB]; cases decide (∑ x' : X, (μ (x',
          y)).toReal * boolSign (f x' y) < 0) <;> rfl
      simp_rw [hrun, boolSign_xor]
      rw [show (∑ x : X, (μ (x, y)).toReal *
          (boolSign (decide (∑ x' : X, (μ (x', y)).toReal * boolSign (f x' y) < 0)) *
            boolSign (f x y))) =
          boolSign (decide (∑ x' : X, (μ (x', y)).toReal * boolSign (f x' y) < 0)) *
            ∑ x : X, (μ (x, y)).toReal * boolSign (f x y) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
      by_cases hneg : ∑ x : X, (μ (x, y)).toReal * boolSign (f x y) < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    exact hvalB ▸ (protoAdvDist_le_advDistRounds hcostB).trans hadv
  -- Step 2: Every 1-round protocol on `μ^n` has advantage `≤ η^n`.
  rw [advDistRounds_le_iff hT]
  intro π hcost
  obtain ⟨proto, hproto_mem, hproto_ge⟩ := exists_det_proto_ge_advDist (μ := prodDistPow μ n)
    (f := xorPow f n) hcost.1
  refine hproto_ge.trans ?_
  rw [protoAdvDist_pure, Fintype.sum_prod_type]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  rcases rounds_le_one_indep proto (hcost.2 proto hproto_mem) with hA | hB
  · calc
      ∑ x : Fin n → X, ∑ y : Fin n → Y, (prodDistPow μ n (x, y)).toReal *
          boolSign (xor (proto.run x y) (xorPow f n x y))
        = ∑ x : Fin n → X, boolSign (proto.run x (fun _ => y₀)) *
            ∑ y : Fin n → Y, (prodDistPow μ n (x, y)).toReal * boolSign (xorPow f n x y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hA x y (fun _ => y₀), boolSign_xor]; ring
      _ ≤ ∑ x : Fin n → X, |∑ y : Fin n → Y, (prodDistPow μ n (x, y)).toReal *
            boolSign (xorPow f n x y)| := by
          refine Finset.sum_le_sum fun x _ => ?_
          calc
            boolSign (proto.run x (fun _ => y₀)) * _
              ≤ |boolSign (proto.run x (fun _ => y₀)) * _| := le_abs_self _
            _ = _ := by rw [abs_mul, abs_boolSign, one_mul]
      _ = (∑ x : X, |∑ y : Y, (μ (x, y)).toReal * boolSign (f x y)|) ^ n := by
          have hinner : ∀ x : Fin n → X,
              |∑ y : Fin n → Y, (prodDistPow μ n (x, y)).toReal * boolSign (xorPow f n x y)| =
                ∏ i : Fin n, |∑ y : Y, (μ (x i, y)).toReal * boolSign (f (x i) y)| := fun x => by
            have h1 : ∑ y : Fin n → Y, (prodDistPow μ n (x, y)).toReal * boolSign (xorPow f n x y) =
                ∏ i : Fin n, ∑ y : Y, (μ (x i, y)).toReal * boolSign (f (x i) y) := by
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [prodDistPow_apply_toReal, boolSign_xorPow, ← Finset.prod_mul_distrib]
            rw [h1, Finset.abs_prod]
          simp_rw [hinner]
          rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) =>
            |∑ y : Y, (μ (x, y)).toReal * boolSign (f x y)|)]
          simp [Finset.prod_const]
      _ ≤ η ^ n := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hA_le n
  · rw [Finset.sum_comm]
    calc
      ∑ y : Fin n → Y, ∑ x : Fin n → X, (prodDistPow μ n (x, y)).toReal *
          boolSign (xor (proto.run x y) (xorPow f n x y))
        = ∑ y : Fin n → Y, boolSign (proto.run (fun _ => x₀) y) *
            ∑ x : Fin n → X, (prodDistPow μ n (x, y)).toReal * boolSign (xorPow f n x y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hB x (fun _ => x₀) y, boolSign_xor]; ring
      _ ≤ ∑ y : Fin n → Y, |∑ x : Fin n → X, (prodDistPow μ n (x, y)).toReal *
            boolSign (xorPow f n x y)| := by
          refine Finset.sum_le_sum fun y _ => ?_
          calc
            boolSign (proto.run (fun _ => x₀) y) * _
              ≤ |boolSign (proto.run (fun _ => x₀) y) * _| := le_abs_self _
            _ = _ := by rw [abs_mul, abs_boolSign, one_mul]
      _ = (∑ y : Y, |∑ x : X, (μ (x, y)).toReal * boolSign (f x y)|) ^ n := by
          have hinner : ∀ y : Fin n → Y,
              |∑ x : Fin n → X, (prodDistPow μ n (x, y)).toReal * boolSign (xorPow f n x y)| =
                ∏ i : Fin n, |∑ x : X, (μ (x, y i)).toReal * boolSign (f x (y i))| := fun y => by
            have h1 : ∑ x : Fin n → X, (prodDistPow μ n (x, y)).toReal * boolSign (xorPow f n x y) =
                ∏ i : Fin n, ∑ x : X, (μ (x, y i)).toReal * boolSign (f x (y i)) := by
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [prodDistPow_apply_toReal, boolSign_xorPow, ← Finset.prod_mul_distrib]
            rw [h1, Finset.abs_prod]
          simp_rw [hinner]
          rw [← Fintype.prod_sum (fun (_ : Fin n) (y : Y) =>
            |∑ x : X, (μ (x, y)).toReal * boolSign (f x y)|)]
          simp [Finset.prod_const]
      _ ≤ η ^ n := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB_le n

/-- Leaf-counting bound for `tuplePow f n`: if every constant protocol has advantage at most $\eta$
on $f$ under $\mu$ ($0 \le \eta \le 1$), then any protocol of depth at most $T \ge 0$ achieves
success probability at most $2^{\lfloor T \rfloor} ((1 + \eta) / 2)^n$ on $f^n$ under $\mu^n$. -/
theorem sucDistRounds_tuplePow_leaf_le {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {r n : ℕ} {C T η : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hη0 : 0 ≤ η) (hadv : advDistRounds r μ C f ≤ η) :
    sucDistRounds r (prodDistPow μ n) T (tuplePow f n) ≤
      (2 : ℝ) ^ (⌊T⌋₊) * ((1 + η) / 2) ^ n := by
  classical
  -- Step 1: For both `b ∈ Bool`, `Pr_μ[f = b] ≤ (1 + η) / 2`.
  have hsingle : ∀ b : Bool,
      ∑ xy : X × Y, (μ xy).toReal * (if f xy.1 xy.2 = b then (1 : ℝ) else 0) ≤ (1 + η) / 2 := by
    intro b
    have hcost0 : PublicCoinHasCostRounds (PMF.pure (Protocol.output (X := X) (Y := Y) b)) C r := by
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
      · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
    have h1 := (protoAdvDist_le_advDistRounds hcost0).trans hadv
    rw [protoAdvDist_eq_two_mul_success_sub_one] at h1
    have h2 : protoSuccessDist (PMF.pure (Protocol.output (X := X) (Y := Y) b)) μ f =
        ∑ xy : X × Y, (μ xy).toReal * (if f xy.1 xy.2 = b then (1 : ℝ) else 0) := by
      simp_rw [protoSuccessDist_eq_sum]
      exact Finset.sum_congr rfl fun xy _ => by
        rw [protoSuccessAt_pure]
        by_cases h : f xy.1 xy.2 = b <;> simp [h]
    linarith
  -- Step 2: For every fixed output vector `v : Fin n → Bool`, `Pr_{μ^n}[f^n = v] ≤ ((1 + η)/2)^n`.
  have hvec : ∀ v : Fin n → Bool,
      ∑ xy : (Fin n → X) × (Fin n → Y),
        (prodDistPow μ n xy).toReal * (if tuplePow f n xy.1 xy.2 = v then (1 : ℝ) else 0) ≤
      ((1 + η) / 2) ^ n := fun v => by
    let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun xy i => (xy.1 i, xy.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.sum_comp]
    have hrew : ∀ z : Fin n → X × Y,
        (prodDistPow μ n (e z)).toReal * (if tuplePow f n (e z).1 (e z).2 = v then (1 : ℝ) else 0) =
        ∏ i : Fin n, ((μ (z i)).toReal * (if f (z i).1 (z i).2 = v i then (1 : ℝ) else 0)) := by
      intro z
      rw [Finset.prod_mul_distrib, prodDistPow_apply_toReal]
      congr 1
      by_cases h : tuplePow f n (e z).1 (e z).2 = v
      · simp only [h, ↓reduceIte]
        exact (Finset.prod_eq_one fun i _ => by
          have hi : f (z i).1 (z i).2 = v i := congrFun h i
          simp [hi]).symm
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin n, f (z i).1 (z i).2 ≠ v i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (i : Fin n) (xy : X × Y) =>
      (μ xy).toReal * (if f xy.1 xy.2 = v i then (1 : ℝ) else 0))]
    have hprod_le : ∀ (s : Finset (Fin n)),
        ∏ i ∈ s, (∑ xy : X × Y, (μ xy).toReal * (if f xy.1 xy.2 = v i then (1 : ℝ) else 0)) ≤
          ∏ _i ∈ s, ((1 + η) / 2) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hsingle (v a)) ih
          (Finset.prod_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (by positivity)
    exact (hprod_le Finset.univ).trans
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  -- Step 3: Every deterministic protocol of depth `≤ ⌊T⌋₊` has at most `2^⌊T⌋₊` leaves (hence at
  -- most `2^⌊T⌋₊` distinct output vectors).
  have hleaves_set : ∀ (proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool)),
      ∃ L : Finset (Fin n → Bool), L.card ≤ proto.leafCount ∧
        ∀ x y, proto.run x y ∈ L := by
    intro proto; induction proto with
    | output z => exact ⟨{z}, by simp, fun _ _ => Finset.mem_singleton_self z⟩
    | alice s p₀ p₁ ih₀ ih₁ =>
      obtain ⟨L₀, hL₀, hr₀⟩ := ih₀
      obtain ⟨L₁, hL₁, hr₁⟩ := ih₁
      refine ⟨L₀ ∪ L₁,
        (Finset.card_union_le L₀ L₁).trans (by simp [Protocol.leafCount_alice]; omega),
        fun x y => ?_⟩
      simp only [Protocol.run_alice]
      cases s x
      · exact Finset.mem_union_left _ (hr₀ x y)
      · exact Finset.mem_union_right _ (hr₁ x y)
    | bob s p₀ p₁ ih₀ ih₁ =>
      obtain ⟨L₀, hL₀, hr₀⟩ := ih₀
      obtain ⟨L₁, hL₁, hr₁⟩ := ih₁
      refine ⟨L₀ ∪ L₁, (Finset.card_union_le L₀ L₁).trans (by simp [Protocol.leafCount_bob]; omega),
        fun x y => ?_⟩
      simp only [Protocol.run_bob]
      cases s y
      · exact Finset.mem_union_left _ (hr₀ x y)
      · exact Finset.mem_union_right _ (hr₁ x y)
  have hdet_le : ∀ proto : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool),
      proto.depth ≤ ⌊T⌋₊ →
      protoSuccessDist (PMF.pure proto) (prodDistPow μ n) (tuplePow f n) ≤
        (2 : ℝ) ^ (⌊T⌋₊) * ((1 + η) / 2) ^ n := fun proto hd => by
    obtain ⟨L, hL_card, hL_mem⟩ := hleaves_set proto
    simp_rw [protoSuccessDist_eq_sum]
    simp_rw [protoSuccessAt_pure]
    have hpt : ∀ xy : (Fin n → X) × (Fin n → Y),
        (if tuplePow f n xy.1 xy.2 = proto.run xy.1 xy.2 then (1 : ℝ) else 0) ≤
          ∑ v ∈ L, (if tuplePow f n xy.1 xy.2 = v then (1 : ℝ) else 0) := fun xy => by
      by_cases h : tuplePow f n xy.1 xy.2 = proto.run xy.1 xy.2
      · simp only [h, ↓reduceIte]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num)
          (hL_mem xy.1 xy.2)).trans' (by simp)
      · simp only [h, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc
      _ ≤ ∑ xy, (prodDistPow μ n xy).toReal *
            ∑ v ∈ L, (if tuplePow f n xy.1 xy.2 = v then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun xy _ => by
            convert mul_le_mul_of_nonneg_left (hpt xy) ENNReal.toReal_nonneg
      _ = ∑ v ∈ L, ∑ xy, (prodDistPow μ n xy).toReal *
            (if tuplePow f n xy.1 xy.2 = v then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _v ∈ L, ((1 + η) / 2) ^ n := Finset.sum_le_sum fun v _ => hvec v
      _ = (L.card : ℝ) * ((1 + η) / 2) ^ n := by simp
      _ ≤ (2 : ℝ) ^ (⌊T⌋₊) * ((1 + η) / 2) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hnat : L.card ≤ 2 ^ (⌊T⌋₊) :=
            hL_card.trans ((Protocol.leafCount_le_two_pow_depth proto).trans
              (Nat.pow_le_pow_right (by norm_num) hd))
          exact_mod_cast hnat
  have hne : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool),
      PublicCoinHasCostRounds π T r ∧
        v = protoSuccessDist π (prodDistPow μ n) (tuplePow f n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output (fun _ => false)), ⟨fun p hp => ?_, fun p hp => ?_⟩, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
  refine csSup_le hne ?_
  rintro v ⟨π, hcost, rfl⟩
  let d := ⌊T⌋₊
  have hP : ∀ p ∈ π.support, p.depth ≤ d := fun p hp => (Nat.le_floor_iff hT).mpr (hcost.1 p hp)
  have := finite_protoDepthLe (Fin n → X) (Fin n → Y) (Fin n → Bool) d
  have := Fintype.ofFinite { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d }
  let w := restrictPublicCoin π hP
  have hsum : protoSuccessDist π (prodDistPow μ n) (tuplePow f n) =
      ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
        (w q).toReal * protoSuccessDist (PMF.pure q.1) (prodDistPow μ n) (tuplePow f n) := by
    simp_rw [protoSuccessDist_eq_sum]
    simp_rw [protoSuccessAt_eq_sum_subtype π hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun xy _ => ?_
    rw [protoSuccessAt_pure]; dsimp only [w]; ring
  rw [hsum]
  calc
    _ ≤ ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
          (w q).toReal * ((2 : ℝ) ^ (⌊T⌋₊) * ((1 + η) / 2) ^ n) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hdet_le q.1 q.2) ENNReal.toReal_nonneg
    _ = (2 : ℝ) ^ (⌊T⌋₊) * ((1 + η) / 2) ^ n := by
      rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul]

end OneRoundBounds

end Papers.arxiv_2312_03076
