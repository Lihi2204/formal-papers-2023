module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.UncondSeedBounds
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical `Cslib` Circuit Bridges (Theorems 1, 3, and 4) and Non-Vacuity Witnesses

Connects Lyu's partitioning-based $\mathsf{AC}^0$ pseudorandom generators directly to the canonical
upstream `Cslib` circuit and alternating-formula carriers:
- `Cslib.Circuits.Boolean.AltFormula n d` (alternating formulas with unbounded fan-in AND/OR gates),
  including bottom-fan-in-`k` Theorem 4 for arbitrary `k : ℕ` (`lyuAltFaninPRG`,
  `lyuAltFaninPRG_fools`, `lyuAltFaninPRG_seed_bound`) and unbounded Theorem 1 (`lyuAltAC0PRG`,
  `lyuAltAC0PRG_fools`, `lyuAltAC0PRG_seed_bound`).
- `Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1` (general unbounded-fan-in
  DAG circuits with `depthWith Unbounded.andOrCost ≤ d` and `c.size ≤ m`), unfolded via
  `Program.wire_induction` into `AC0Formula n d` of size `≤ (n + m + 1)^d`, yielding both
  Theorem 1 (`lyuDagAC0PRG`, `lyuDagAC0PRG_fools`, `lyuDagAC0PRG_seed_bound`) and its unconditional
  standard-Lean-axioms instantiation (`lyuUncondDagAC0PRG`, `lyuUncondDagAC0PRG_fools`,
  `lyuUncondDagAC0PRG_seed_bound`).
- Concrete non-degenerate intended-domain joint non-vacuity witnesses on `n = 2` variables for the
  headline generators, circuit classes, `CNFPRGProvider`, `IsKWisePBounded`, and `HasPartialDT`.
-/

public section

namespace Papers.arxiv_2301_10102

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Depth Lifting for `AC0Formula` -/

/-- Lift an `AC0Formula n d` to depth `d + 1`, preserving both evaluation and size. -/
@[expose] def ac0LiftOne {n : ℕ} : (d : ℕ) → AC0Formula n d → AC0Formula n (d + 1)
  | 0, b => .base b
  | _ + 1, .base b => .base b
  | d + 1, .bigOr cs => .bigOr (cs.map (ac0LiftOne d))
  | d + 1, .bigAnd cs => .bigAnd (cs.map (ac0LiftOne d))

/-- `ac0LiftOne` preserves `AC0Formula.size`. -/
theorem ac0LiftOne_size {n : ℕ} : ∀ (d : ℕ) (F : AC0Formula n d), (ac0LiftOne d F).size = F.size
  | 0, _ => rfl
  | _ + 1, .base _ => rfl
  | d + 1, .bigOr cs => by
    change 1 + ((cs.map (ac0LiftOne d)).map AC0Formula.size).sum =
      1 + (cs.map AC0Formula.size).sum
    rw [List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => ac0LiftOne_size d c
  | d + 1, .bigAnd cs => by
    change 1 + ((cs.map (ac0LiftOne d)).map AC0Formula.size).sum =
      1 + (cs.map AC0Formula.size).sum
    rw [List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => ac0LiftOne_size d c

/-- `ac0LiftOne` preserves `AC0Formula.eval`. -/
theorem ac0LiftOne_eval {n : ℕ} :
    ∀ (d : ℕ) (F : AC0Formula n d) (x : Assignment n), (ac0LiftOne d F).eval x = F.eval x
  | 0, _, _ => rfl
  | _ + 1, .base _, _ => rfl
  | d + 1, .bigOr cs, x => by
    change (cs.map (ac0LiftOne d)).any (fun c => c.eval x) = cs.any (fun c => c.eval x)
    rw [List.any_map]
    exact List.any_congr rfl fun c => ac0LiftOne_eval d c x
  | d + 1, .bigAnd cs, x => by
    change (cs.map (ac0LiftOne d)).all (fun c => c.eval x) = cs.all (fun c => c.eval x)
    rw [List.all_map]
    exact List.all_congr rfl fun c => ac0LiftOne_eval d c x

/-- Lift an `AC0Formula n d` to depth `d + k`, preserving evaluation and size. -/
@[expose] def ac0LiftAdd {n : ℕ} {d : ℕ} : (k : ℕ) → AC0Formula n d → AC0Formula n (d + k)
  | 0, F => F
  | k + 1, F => ac0LiftOne (d + k) (ac0LiftAdd k F)

/-- `ac0LiftAdd` preserves `AC0Formula.size`. -/
theorem ac0LiftAdd_size {n d : ℕ} :
    ∀ (k : ℕ) (F : AC0Formula n d), (ac0LiftAdd k F).size = F.size
  | 0, _ => rfl
  | k + 1, F => (ac0LiftOne_size (d + k) (ac0LiftAdd k F)).trans (ac0LiftAdd_size k F)

/-- `ac0LiftAdd` preserves `AC0Formula.eval`. -/
theorem ac0LiftAdd_eval {n d : ℕ} :
    ∀ (k : ℕ) (F : AC0Formula n d) (x : Assignment n), (ac0LiftAdd k F).eval x = F.eval x
  | 0, _, _ => rfl
  | k + 1, F, x => (ac0LiftOne_eval (d + k) (ac0LiftAdd k F) x).trans (ac0LiftAdd_eval k F x)

/-- Lift an `AC0Formula n d₁` to any greater-or-equal depth `d₂`, preserving evaluation and size. -/
@[expose] def ac0LiftTo {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (F : AC0Formula n d₁) : AC0Formula n d₂ :=
  (Nat.add_sub_of_le h) ▸ ac0LiftAdd (d₂ - d₁) F

/-- `ac0LiftTo` preserves `AC0Formula.size`. -/
theorem ac0LiftTo_size {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (F : AC0Formula n d₁) :
    (ac0LiftTo h F).size = F.size := by
  unfold ac0LiftTo
  have hcast : ∀ {a b : ℕ} (heq : a = b) (G : AC0Formula n a), (heq ▸ G).size = G.size := by
    rintro a _ rfl G; rfl
  rw [hcast, ac0LiftAdd_size]

/-- `ac0LiftTo` preserves `AC0Formula.eval`. -/
theorem ac0LiftTo_eval {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (F : AC0Formula n d₁) (x : Assignment n) :
    (ac0LiftTo h F).eval x = F.eval x := by
  unfold ac0LiftTo
  have hcast : ∀ {a b : ℕ} (heq : a = b) (G : AC0Formula n a), (heq ▸ G).eval x = G.eval x := by
    rintro a _ rfl G; rfl
  rw [hcast, ac0LiftAdd_eval]

/-! ### Bridge 1: Canonical `Cslib.Circuits.Boolean.AltFormula` (Theorems 1 and 4) -/

/-- Translate a `Cslib.Circuits.Boolean.AltFormula n d` with root operation `op` into an
equivalent `AC0Formula n d`, deduplicating literals at depth `1` so size is bounded by
`(2 * n + 1) * f.size`. -/
@[expose] def altFormulaToAC0 {n : ℕ} :
    {d : ℕ} → AltOp → AltFormula n d → AC0Formula n d
  | 0, _, l => .lit l
  | 1, .and, ls => .bigAnd (ls.dedup.map AC0Base.lit)
  | 1, .or, ls => .bigOr (ls.dedup.map AC0Base.lit)
  | _ + 2, .and, fs => .bigAnd (fs.map (altFormulaToAC0 .or))
  | _ + 2, .or, fs => .bigOr (fs.map (altFormulaToAC0 .and))

/-- `altFormulaToAC0` preserves evaluation on all inputs. -/
theorem altFormulaToAC0_eval {n : ℕ} :
    ∀ {d : ℕ} (op : AltOp) (f : AltFormula n d) (x : Assignment n),
      (altFormulaToAC0 op f).eval x = AltFormula.eval op f x
  | 0, _, _, _ => rfl
  | 1, .and, ls, x => by
    change (ls.dedup.map AC0Base.lit).all (fun b => b.eval x) =
      ls.all (fun l => Cslib.Logic.PL.Literal.eval x l)
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, List.mem_dedup]
    rfl
  | 1, .or, ls, x => by
    change (ls.dedup.map AC0Base.lit).any (fun b => b.eval x) =
      ls.any (fun l => Cslib.Logic.PL.Literal.eval x l)
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, Function.comp_apply, List.mem_dedup]
    rfl
  | d + 2, .and, fs, x => by
    change (fs.map (altFormulaToAC0 .or)).all (fun c => c.eval x) =
      fs.all (fun c => AltFormula.eval .or c x)
    rw [List.all_map]
    exact List.all_congr rfl fun c => altFormulaToAC0_eval .or c x
  | d + 2, .or, fs, x => by
    change (fs.map (altFormulaToAC0 .and)).any (fun c => c.eval x) =
      fs.any (fun c => AltFormula.eval .and c x)
    rw [List.any_map]
    exact List.any_congr rfl fun c => altFormulaToAC0_eval .and c x

/-- Size bound for `altFormulaToAC0`: for every `d ≥ 1`,
`(altFormulaToAC0 op f).size ≤ (2 * n + 1) * f.size`. -/
theorem altFormulaToAC0_size_le {n : ℕ} :
    ∀ {d : ℕ} (op : AltOp) (f : AltFormula n (d + 1)),
      (altFormulaToAC0 op f).size ≤ (2 * n + 1) * AltFormula.size f
  | 0, op, ls => by
    have hdedup_len : ls.dedup.length ≤ 2 * n := by
      have h1 : ls.dedup.length = ls.dedup.toFinset.card :=
        (List.toFinset_card_of_nodup (List.nodup_dedup ls)).symm
      have h2 : ls.dedup.toFinset.card ≤ Fintype.card (Literal n) := Finset.card_le_univ _
      have h3 : Fintype.card (Literal n) = 2 * n := by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
      omega
    have hmap_sum : ∀ l : List (Literal n),
        ((l.map AC0Base.lit).map (@AC0Formula.size n 0)).sum = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons _ tl ih =>
        change 1 + ((tl.map AC0Base.lit).map (@AC0Formula.size n 0)).sum = tl.length + 1
        omega
    have hfsize : AltFormula.size (d := 1) ls = 1 := by
      change 1 + (ls.map fun _ => 0).sum = 1
      simp
    rw [hfsize, mul_one]
    cases op
    · change 1 + ((ls.dedup.map AC0Base.lit).map (@AC0Formula.size n 0)).sum ≤ 2 * n + 1
      rw [hmap_sum]; omega
    · change 1 + ((ls.dedup.map AC0Base.lit).map (@AC0Formula.size n 0)).sum ≤ 2 * n + 1
      rw [hmap_sum]; omega
  | d + 1, op, fs => by
    have hsum_le : ∀ (op' : AltOp) (gs : List (AltFormula n (d + 1))),
        ((gs.map (altFormulaToAC0 op')).map AC0Formula.size).sum ≤
          (2 * n + 1) * (gs.map AltFormula.size).sum := by
      intro op' gs
      induction gs with
      | nil => simp
      | cons g tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add (altFormulaToAC0_size_le op' g) ih
    have hfsize : AltFormula.size (d := d + 2) fs = 1 + (fs.map AltFormula.size).sum := rfl
    rw [hfsize, Nat.mul_add, mul_one]
    cases op
    · change 1 + ((fs.map (altFormulaToAC0 .or)).map AC0Formula.size).sum ≤
        (2 * n + 1) + (2 * n + 1) * (fs.map AltFormula.size).sum
      have h := hsum_le .or fs
      omega
    · change 1 + ((fs.map (altFormulaToAC0 .and)).map AC0Formula.size).sum ≤
        (2 * n + 1) + (2 * n + 1) * (fs.map AltFormula.size).sum
      have h := hsum_le .and fs
      omega

/-- Seed length of Lyu's PRG on canonical `Cslib.Circuits.Boolean.AltFormula n d` of size `≤ m`. -/
@[expose] def lyuAltAC0PRGSeedLen (base : CNFPRGProvider) (n m d epsInv : ℕ) : ℕ :=
  lyuAC0PRGSeedLen base n ((2 * n + 1) * m) d epsInv

/-- **Lyu's $\mathsf{AC}^0$ PRG over Canonical `Cslib.Circuits.Boolean.AltFormula n d`
(Theorem 1)**. -/
@[expose] noncomputable def lyuAltAC0PRG (base : CNFPRGProvider) (n m d epsInv : ℕ) :
    Assignment (lyuAltAC0PRGSeedLen base n m d epsInv) → Assignment n :=
  lyuAC0PRG base n ((2 * n + 1) * m) d epsInv

/-- **Theorem 1 Correctness over `Cslib.Circuits.Boolean.AltFormula`**:
for every valid `base : CNFPRGProvider`, `lyuAltAC0PRG base n m d epsInv` `(1 / epsInv)`-fools
every `AltFormula n d` (`d ≥ 1`) of size `≤ m` with either `.and` or `.or` at the root. -/
theorem lyuAltAC0PRG_fools (base : CNFPRGProvider) (hbase : base.IsValid)
    (n m d epsInv : ℕ) (hd1 : 1 ≤ d) (heps1 : 1 ≤ epsInv) :
    EpsFools (lyuAltAC0PRG base n m d epsInv)
      {f : BoolFunc n | ∃ (op : AltOp) (F : AltFormula n d),
        AltFormula.size F ≤ m ∧ (fun x => AltFormula.eval op F x) = f}
      (1 / (epsInv : ℝ)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨r, rfl⟩
  intro f hf
  rcases hf with ⟨op, F, hFsize, hFeval⟩
  refine lyuAC0PRG_spec base hbase n ((2 * n + 1) * m) (r + 1) epsInv heps1 f ?_
  refine ⟨altFormulaToAC0 op F, ?_, ?_⟩
  · exact le_trans (altFormulaToAC0_size_le op F) (Nat.mul_le_mul_left _ hFsize)
  · funext x
    rw [altFormulaToAC0_eval, ← hFeval]

/-- Helper transferring an `O_d((log M)^(d - 1) * log(M * epsInv) * log log M)` seed bound
from `M = P(m) ≤ (m + 2)^c` back to `m`. -/
private theorem seed_bound_poly_size_transfer (d c : ℕ) (hc1 : 1 ≤ c) :
    ∀ {m M epsInv : ℕ}, 2 ≤ m → 1 ≤ epsInv → M ≤ (m + 2) ^ c →
      (Nat.clog 2 (M + 2)) ^ (d - 1) * Nat.clog 2 (M * epsInv + 2) *
        Nat.clog 2 (Nat.clog 2 (M + 2) + 2) ≤
      ((c + 1) ^ (d - 1) * (c + 3) * (c + 2)) *
        (Nat.clog 2 (m + 2)) ^ (d - 1) * Nat.clog 2 (m * epsInv + 2) *
        Nat.clog 2 (Nat.clog 2 (m + 2) + 2) := by
  intro m M epsInv hm2 heps1 hMpow
  let L := Nat.clog 2 (m + 2)
  let E := Nat.clog 2 (m * epsInv + 2)
  let LL := Nat.clog 2 (L + 2)
  have hL2 : 2 ≤ L := two_le_clog2_add_two hm2
  have hLE : L ≤ E :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right m heps1) 2)
  have hE2 : 2 ≤ E := le_trans hL2 hLE
  have hcl1 : Nat.clog 2 (M + 2) ≤ (c + 1) * L := clog2_add_two_le_of_pow hm2 hc1 hMpow
  have hcl3 : Nat.clog 2 (Nat.clog 2 (M + 2) + 2) ≤ (c + 2) * LL := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have hL_pow : L + 2 ≤ 2 ^ LL := Nat.le_pow_clog (by norm_num) (L + 2)
    have hlin : ∀ k : ℕ, 1 ≤ k → k * (L + 2) ≤ (L + 2) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        cases k' with
        | zero => simp
        | succ k'' =>
          have ih1 := ih (by omega)
          have hge : L + 2 ≤ (L + 2) ^ (k'' + 1) := Nat.le_self_pow (by omega) _
          calc
            (k'' + 2) * (L + 2) = (k'' + 1) * (L + 2) + (L + 2) := by ring
            _ ≤ (L + 2) ^ (k'' + 1) + (L + 2) ^ (k'' + 1) := Nat.add_le_add ih1 hge
            _ = 2 * (L + 2) ^ (k'' + 1) := by ring
            _ ≤ (L + 2) * (L + 2) ^ (k'' + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = (L + 2) ^ (k'' + 2) := by ring
    calc
      Nat.clog 2 (M + 2) + 2 ≤ (c + 1) * L + 2 := Nat.add_le_add_right hcl1 2
      _ ≤ (c + 2) * (L + 2) := by
          have hr : (c + 2) * (L + 2) = (c + 1) * L + 2 + (2 * c + L + 2) := by ring
          omega
      _ ≤ (L + 2) ^ (c + 2) := hlin (c + 2) (by omega)
      _ ≤ (2 ^ LL) ^ (c + 2) := Nat.pow_le_pow_left hL_pow _
      _ = 2 ^ ((c + 2) * LL) := by rw [← Nat.pow_mul, mul_comm]
  have hcl2 : Nat.clog 2 (M * epsInv + 2) ≤ (c + 3) * E := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have hM_2L : M ≤ 2 ^ (c * L) := by
      calc
        M ≤ (m + 2) ^ c := hMpow
        _ ≤ (2 ^ L) ^ c := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) c
        _ = 2 ^ (c * L) := by rw [← Nat.pow_mul, mul_comm]
    have hM_2E : M ≤ 2 ^ (c * E) :=
      le_trans hM_2L (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left c hLE))
    have he_2E : epsInv ≤ 2 ^ E :=
      le_trans (le_trans (Nat.le_mul_of_pos_left epsInv (by omega)) (Nat.le_add_right _ 2))
        (Nat.le_pow_clog (by norm_num) _)
    have h2_le : 2 ≤ 2 ^ (c * E) * 2 ^ E := by
      have h1 : 1 ≤ 2 ^ (c * E) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ≤ 2 ^ E := le_trans (by norm_num : 2 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) hE2)
      calc
        2 = 1 * 2 := (one_mul 2).symm
        _ ≤ 2 ^ (c * E) * 2 ^ E := Nat.mul_le_mul h1 h2
    calc
      M * epsInv + 2 ≤ 2 ^ (c * E) * 2 ^ E + 2 ^ (c * E) * 2 ^ E :=
          Nat.add_le_add (Nat.mul_le_mul hM_2E he_2E) h2_le
      _ = 2 ^ 1 * (2 ^ (c * E) * 2 ^ E) := by ring
      _ = 2 ^ (1 + (c * E + E)) := by simp only [← Nat.pow_add]
      _ ≤ 2 ^ ((c + 3) * E) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hr : (c + 3) * E = c * E + E + 2 * E := by ring
          omega
  calc
    (Nat.clog 2 (M + 2)) ^ (d - 1) * Nat.clog 2 (M * epsInv + 2) *
        Nat.clog 2 (Nat.clog 2 (M + 2) + 2)
      ≤ ((c + 1) * L) ^ (d - 1) * ((c + 3) * E) * ((c + 2) * LL) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hcl1 _) hcl2) hcl3
    _ = ((c + 1) ^ (d - 1) * (c + 3) * (c + 2)) * L ^ (d - 1) * E * LL := by
          rw [mul_pow]; ring

/-- **Theorem 1 Seed-Length Bound over `Cslib.Circuits.Boolean.AltFormula`**:
for every `d ≥ 2`, `lyuAltAC0PRG` achieves seed length
`O_d((log₂ m)^(d - 1) * log₂(m / eps) * log₂(log₂ m))`. -/
theorem lyuAltAC0PRG_seed_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤
        C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2))
    (d : ℕ) (hd2 : 2 ≤ d) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n m epsInv : ℕ), n ≤ m → 2 ≤ m → 1 ≤ epsInv →
        lyuAltAC0PRGSeedLen base n m d epsInv ≤
          C_d * (Nat.clog 2 (m + 2)) ^ (d - 1) *
            Nat.clog 2 (m * epsInv + 2) *
            Nat.clog 2 (Nat.clog 2 (m + 2) + 2) := by
  obtain ⟨C₀, hC₀, hsb⟩ := lyuAC0PRG_seed_bound base C_base hbase_seed d hd2
  let K := 4 ^ (d - 1) * 6 * 5
  refine ⟨C₀ * K, Nat.mul_pos hC₀ (by dsimp only [K]; positivity), ?_⟩
  intro n m epsInv hnm hm2 heps1
  let M := (2 * n + 1) * m
  have hnM : n ≤ M := by
    dsimp only [M]
    have h1 : 1 ≤ 2 * n + 1 := by omega
    calc
      n ≤ 1 * m := by rw [one_mul]; exact hnm
      _ ≤ (2 * n + 1) * m := Nat.mul_le_mul_right m h1
  have hM2 : 2 ≤ M := by
    dsimp only [M]
    have h1 : 1 ≤ 2 * n + 1 := by omega
    calc
      2 ≤ 1 * m := by omega
      _ ≤ (2 * n + 1) * m := Nat.mul_le_mul_right m h1
  have hMpow : M ≤ (m + 2) ^ 3 := by
    dsimp only [M]
    have h1 : 2 * n + 1 ≤ 2 * m + 1 := by omega
    have h2 : (2 * m + 1) * m ≤ (m + 2) ^ 3 := by
      have hr : (m + 2) ^ 3 = m ^ 3 + 6 * m ^ 2 + 12 * m + 8 := by ring
      have hl : (2 * m + 1) * m = 2 * m ^ 2 + m := by ring
      omega
    exact le_trans (Nat.mul_le_mul_right m h1) h2
  have h1 := hsb n M epsInv hnM hM2 heps1
  have h2 := seed_bound_poly_size_transfer d 3 (by norm_num) hm2 heps1 hMpow
  calc
    lyuAltAC0PRGSeedLen base n m d epsInv
      ≤ C₀ * ((Nat.clog 2 (M + 2)) ^ (d - 1) * Nat.clog 2 (M * epsInv + 2) *
          Nat.clog 2 (Nat.clog 2 (M + 2) + 2)) := by
          simpa [lyuAltAC0PRGSeedLen, M, mul_assoc] using h1
    _ ≤ C₀ * (K * (Nat.clog 2 (m + 2)) ^ (d - 1) * Nat.clog 2 (m * epsInv + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2)) := Nat.mul_le_mul_left C₀ h2
    _ = C₀ * K * (Nat.clog 2 (m + 2)) ^ (d - 1) * Nat.clog 2 (m * epsInv + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2) := by ring

/-! ### Theorem 4 over `Cslib.Circuits.Boolean.AltFormula` with Arbitrary Bottom Fan-In `k` -/

/-- Bottom fan-in bound for `Cslib.Circuits.Boolean.AltFormula n d`: every depth-1 gate has at most
`k` literal inputs. -/
@[expose] def AltFormula.BottomFanInAtMost {n : ℕ} (k : ℕ) : {d : ℕ} → AltFormula n d → Prop
  | 0, _ => True
  | 1, ls => ls.length ≤ k
  | _ + 2, fs => ∀ f ∈ fs, AltFormula.BottomFanInAtMost k f

/-- `AltFormula.neg` preserves `BottomFanInAtMost`. -/
theorem altFormula_neg_bottomFanInAtMost {n k : ℕ} :
    ∀ {d : ℕ} {f : AltFormula n d},
      AltFormula.BottomFanInAtMost k f → AltFormula.BottomFanInAtMost k (AltFormula.neg f)
  | 0, _, _ => trivial
  | 1, ls, h => by
    simpa [AltFormula.BottomFanInAtMost, AltFormula.neg, AltFormula.mapInputs] using h
  | d + 2, fs, h => by
    intro g hg
    rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
    exact altFormula_neg_bottomFanInAtMost (h f hf)

/-- An `AltFormula n (d + 1)` with bottom fan-in `0` computes a constant Boolean function. -/
theorem altFormula_bottomFanInZero_const {n : ℕ} :
    ∀ {d : ℕ} (op : AltOp) (f : AltFormula n (d + 1)),
      AltFormula.BottomFanInAtMost 0 f →
      ∀ x : Assignment n, AltFormula.eval op f x = AltFormula.eval op f (fun _ => false)
  | 0, op, ls, h, x => by
    have hnil : ls = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst hnil
    cases op <;> rfl
  | d + 1, op, fs, h, x => by
    cases op
    · change fs.all (fun g => AltFormula.eval .or g x) =
        fs.all (fun g => AltFormula.eval .or g (fun _ => false))
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact forall₂_congr fun g hg => by
        rw [altFormula_bottomFanInZero_const .or g (h g hg) x]
    · change fs.any (fun g => AltFormula.eval .and g x) =
        fs.any (fun g => AltFormula.eval .and g (fun _ => false))
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact exists_congr fun g => and_congr_right fun hg => by
        rw [altFormula_bottomFanInZero_const .and g (h g hg) x]

/-- Direct translation from a depth-`(r + 2)` `.or`-rooted `AltFormula n (r + 2)` to a
`LayeredFormula n r` preserving bottom width `k`. -/
@[expose] def altOrToLayered {n : ℕ} : (r : ℕ) → AltFormula n (r + 2) → LayeredFormula n r
  | 0, fs => fs
  | r + 1, fs => LayeredStep.orNeg (fs.map fun g => altOrToLayered r (AltFormula.neg g))

/-- Complete specification of `altOrToLayered`: evaluation, gate count, bottom width/length,
and total bottom-DNF term sum. -/
theorem altOrToLayered_spec {n k : ℕ} :
    ∀ (r : ℕ) (F : AltFormula n (r + 2)),
      AltFormula.BottomFanInAtMost k F →
      (∀ x : Assignment n, (altOrToLayered r F).eval x = AltFormula.eval .or F x) ∧
      (altOrToLayered r F).nodeCount ≤ AltFormula.size F ∧
      (∀ G ∈ (altOrToLayered r F).bottomDNFs, G.WidthAtMost k ∧ G.length ≤ AltFormula.size F) ∧
      (((altOrToLayered r F).bottomDNFs).map List.length).sum ≤ AltFormula.size F := by
  intro r
  induction r with
  | zero =>
    intro F hbf
    have hlen_le : F.length ≤ AltFormula.size (d := 2) F := by
      have h1 : F.length ≤ (F.map (@AltFormula.size n 1)).sum := by
        clear hbf
        induction F with
        | nil => simp
        | cons t tl ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have ht1 : 1 ≤ AltFormula.size (d := 1) t := by
            change 1 ≤ 1 + (t.map _).sum; omega
          omega
      change F.length ≤ 1 + (F.map (@AltFormula.size n 1)).sum
      omega
    refine ⟨fun x => rfl, ?_, ?_, ?_⟩
    · change 1 ≤ 1 + (F.map (@AltFormula.size n 1)).sum; omega
    · intro G hG
      change G ∈ [F] at hG
      rw [List.mem_singleton] at hG
      subst hG
      exact ⟨fun T hT => hbf T hT, hlen_le⟩
    · change F.length + 0 ≤ AltFormula.size (d := 2) F
      omega
  | succ r ih =>
    intro F hbf
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · change (F.map fun g => altOrToLayered r (AltFormula.neg g)).any (fun c => !(c.eval x)) =
        F.any (fun g => AltFormula.eval .and g x)
      rw [List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_apply]
      constructor
      · rintro ⟨g, hg, hgx⟩
        refine ⟨g, hg, ?_⟩
        have hneg := AltFormula.eval_neg g .and x
        dsimp only [AltOp.dual] at hneg
        rw [(ih (AltFormula.neg g) (altFormula_neg_bottomFanInAtMost (hbf g hg))).1 x,
          hneg, Bool.not_not] at hgx
        exact hgx
      · rintro ⟨g, hg, hgx⟩
        refine ⟨g, hg, ?_⟩
        have hneg := AltFormula.eval_neg g .and x
        dsimp only [AltOp.dual] at hneg
        rw [(ih (AltFormula.neg g) (altFormula_neg_bottomFanInAtMost (hbf g hg))).1 x,
          hneg, Bool.not_not]
        exact hgx
    · change max 1 ((F.map fun g => altOrToLayered r (AltFormula.neg g)).map
          LayeredFormula.nodeCount).sum ≤
        1 + (F.map (@AltFormula.size n (r + 2))).sum
      have hsum : ∀ gs : List (AltFormula n (r + 2)),
          (∀ g ∈ gs, AltFormula.BottomFanInAtMost k g) →
          ((gs.map fun g => altOrToLayered r (AltFormula.neg g)).map
              LayeredFormula.nodeCount).sum ≤ (gs.map (@AltFormula.size n (r + 2))).sum := by
        intro gs hgs
        induction gs with
        | nil => simp
        | cons g tl ihtl =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := (ih (AltFormula.neg g)
            (altFormula_neg_bottomFanInAtMost (hgs g List.mem_cons_self))).2.1
          rw [AltFormula.size_neg] at h1
          exact Nat.add_le_add h1 (ihtl fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
      have hsumF := hsum F hbf
      omega
    · intro G hG
      change G ∈ (F.map fun g => altOrToLayered r (AltFormula.neg g)).flatMap
          LayeredFormula.bottomDNFs at hG
      rcases List.mem_flatMap.mp hG with ⟨c, hc, hGc⟩
      rcases List.mem_map.mp hc with ⟨g, hg, rfl⟩
      have hsp := (ih (AltFormula.neg g) (altFormula_neg_bottomFanInAtMost (hbf g hg))).2.2.1 G hGc
      rw [AltFormula.size_neg] at hsp
      have hg_le : AltFormula.size g ≤ AltFormula.size (d := r + 3) F := by
        change AltFormula.size g ≤ 1 + (F.map (@AltFormula.size n (r + 2))).sum
        have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := @AltFormula.size n (r + 2)) hg)
        omega
      exact ⟨hsp.1, le_trans hsp.2 hg_le⟩
    · change (((F.map fun g => altOrToLayered r (AltFormula.neg g)).flatMap
          LayeredFormula.bottomDNFs).map List.length).sum ≤
        1 + (F.map (@AltFormula.size n (r + 2))).sum
      have hsum : ∀ gs : List (AltFormula n (r + 2)),
          (∀ g ∈ gs, AltFormula.BottomFanInAtMost k g) →
          (((gs.map fun g => altOrToLayered r (AltFormula.neg g)).flatMap
              LayeredFormula.bottomDNFs).map List.length).sum ≤
            (gs.map (@AltFormula.size n (r + 2))).sum := by
        intro gs hgs
        induction gs with
        | nil => simp
        | cons g tl ihtl =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append,
            List.sum_cons]
          have h1 := (ih (AltFormula.neg g)
            (altFormula_neg_bottomFanInAtMost (hgs g List.mem_cons_self))).2.2.2
          rw [AltFormula.size_neg] at h1
          exact Nat.add_le_add h1 (ihtl fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
      have hsumF := hsum F hbf
      omega

/-- Adaptive seed length for Lyu's Theorem 4 PRG over `AltFormula n d` with bottom fan-in `≤ k`
(valid for **every** `k : ℕ`). -/
@[expose] def lyuAltFaninPRGSeedLen (base : CNFPRGProvider) (n m d k epsInv : ℕ) : ℕ :=
  if k = 0 then 0
  else if k ≤ Nat.clog 2 (m + 2) then
    match d with
    | 0 => 0
    | 1 => 0
    | r + 2 => lyuFaninAC0PRGSeedLen base n (m * k) r k epsInv
  else
    lyuAltAC0PRGSeedLen base n m d epsInv

/-- **Lyu's Theorem 4 PRG over `Cslib.Circuits.Boolean.AltFormula n d` with Arbitrary Bottom
Fan-In `k`**: dispatches between `0` bits (when `k = 0`, constant functions), `lyuFaninAC0PRG`
(when `1 ≤ k ≤ log₂(m + 2)`), and `lyuAltAC0PRG` (when `k > log₂(m + 2)`). -/
@[expose] noncomputable def lyuAltFaninPRG (base : CNFPRGProvider) (n m d k epsInv : ℕ) :
    Assignment (lyuAltFaninPRGSeedLen base n m d k epsInv) → Assignment n :=
  if hk0 : k = 0 then
    fun _ _ => false
  else if hkL : k ≤ Nat.clog 2 (m + 2) then
    match d with
    | 0 => fun _ _ => false
    | 1 => fun _ _ => false
    | r + 2 =>
      fun seed =>
        lyuFaninAC0PRG base n (m * k) r k epsInv
          (seed ∘ Fin.cast (by simp [lyuAltFaninPRGSeedLen, hk0, hkL]))
  else
    fun seed =>
      lyuAltAC0PRG base n m d epsInv
        (seed ∘ Fin.cast (by simp [lyuAltFaninPRGSeedLen, hk0, hkL]))

/-- **Theorem 4 Correctness over `Cslib.Circuits.Boolean.AltFormula`**:
for every `d ≥ 2`, `k : ℕ`, and valid `base : CNFPRGProvider`, `lyuAltFaninPRG base n m d k epsInv`
`(1 / epsInv)`-fools every depth-`d` `AltFormula n d` of size `≤ m` and bottom fan-in `≤ k`. -/
theorem lyuAltFaninPRG_fools (base : CNFPRGProvider) (hbase : base.IsValid)
    (n m d k epsInv : ℕ) (hd2 : 2 ≤ d) (heps1 : 1 ≤ epsInv) :
    EpsFools (lyuAltFaninPRG base n m d k epsInv)
      {f : BoolFunc n | ∃ (op : AltOp) (F : AltFormula n d),
        AltFormula.size F ≤ m ∧ AltFormula.BottomFanInAtMost k F ∧
        (fun x => AltFormula.eval op F x) = f}
      (1 / (epsInv : ℝ)) := by
  intro f hf
  rcases hf with ⟨op, F, hFsize, hbf, hFeval⟩
  by_cases hk0 : k = 0
  · subst hk0
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨r, rfl⟩
    have hconst : ∀ x : Assignment n, f x = f (fun _ => false) := by
      intro x
      rw [← hFeval]
      exact altFormula_bottomFanInZero_const op F hbf x
    have hprg_eq : prgBitExp (lyuAltFaninPRG base n m (r + 1) 0 epsInv) f =
        if f (fun _ => false) then (1 : ℝ) else 0 := by
      rw [prgBitExp_eq_avg]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 ^ lyuAltFaninPRGSeedLen base n m (r + 1) 0 epsInv : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hunif_eq : unifBitExp f = if f (fun _ => false) then (1 : ℝ) else 0 := by
      rw [unifBitExp_eq_avg]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 ^ n : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hprg_eq, hunif_eq, sub_self, abs_zero]
    positivity
  · by_cases hkL : k ≤ Nat.clog 2 (m + 2)
    · rcases d with _ | _ | r
      · omega
      · omega
      · have hcast_eq : lyuAltFaninPRGSeedLen base n m (r + 2) k epsInv =
            lyuFaninAC0PRGSeedLen base n (m * k) r k epsInv := by
          simp [lyuAltFaninPRGSeedLen, hk0, hkL]
        have hprg_eq : prgBitExp (lyuAltFaninPRG base n m (r + 2) k epsInv) f =
            prgBitExp (lyuFaninAC0PRG base n (m * k) r k epsInv) f := by
          rw [prgBitExp_eq_avg, prgBitExp_eq_avg]
          let e : Assignment (lyuAltFaninPRGSeedLen base n m (r + 2) k epsInv) ≃
              Assignment (lyuFaninAC0PRGSeedLen base n (m * k) r k epsInv) :=
            Equiv.arrowCongr (finCongr hcast_eq) (Equiv.refl Bool)
          rw [← Equiv.sum_comp e.symm]
          congr 1
          · rw [hcast_eq]
          · refine Finset.sum_congr rfl fun z _ => ?_
            have harg : lyuAltFaninPRG base n m (r + 2) k epsInv (e.symm z) =
                lyuFaninAC0PRG base n (m * k) r k epsInv z := by
              unfold lyuAltFaninPRG
              simp only [hk0, hkL, ↓reduceDIte]
              congr 1
            rw [harg]
        rw [hprg_eq]
        have hk1 : 1 ≤ k := by omega
        have hmk : max 1 k = k := max_eq_right hk1
        have hF_mk : AltFormula.size F ≤ m * k :=
          le_trans hFsize (Nat.le_mul_of_pos_right m hk1)
        have hdo : ∀ (F₀ : AltFormula n (r + 2)),
            AltFormula.size F₀ ≤ m → AltFormula.BottomFanInAtMost k F₀ →
            |prgBitExp (lyuFaninAC0PRG base n (m * k) r k epsInv)
                (fun x => AltFormula.eval .or F₀ x) -
              unifBitExp (fun x => AltFormula.eval .or F₀ x)| ≤ 1 / (epsInv : ℝ) := by
          intro F₀ hF₀size hbf₀
          obtain ⟨hev, hcnt, hbot, hsum⟩ := altOrToLayered_spec r F₀ hbf₀
          let hL := altOrToLayered r F₀
          have hact : (layeredActiveVars hL).card ≤ max 1 (m * k) := by
            have h1 := card_layeredActiveVars_le_sum_leafCount hL
            have h2 : (hL.bottomDNFs.map dnfLeafCount).sum ≤
                (hL.bottomDNFs.map List.length).sum * k := by
              have hall : ∀ l : List (DNF n), (∀ G ∈ l, G.WidthAtMost k) →
                  (l.map dnfLeafCount).sum ≤ (l.map List.length).sum * k := by
                intro l hl
                induction l with
                | nil => simp
                | cons G tl ih =>
                  simp only [List.map_cons, List.sum_cons, Nat.add_mul]
                  exact Nat.add_le_add (dnfLeafCount_le_mul (hl G List.mem_cons_self))
                    (ih fun G' hG' => hl G' (List.mem_cons_of_mem G hG'))
              exact hall hL.bottomDNFs (fun G hG => (hbot G hG).1)
            exact le_trans h1 (le_trans h2
              (le_trans (Nat.mul_le_mul_right k (le_trans hsum hF₀size)) (le_max_right 1 _)))
          have hf0 := lyuFaninAC0PRG_spec base hbase n (m * k) r k epsInv heps1 hL.eval
            ⟨hL,
              le_trans hcnt (le_trans hF₀size (le_trans (Nat.le_mul_of_pos_right m hk1)
                (le_max_right 1 _))),
              fun G hG => ⟨by rw [hmk]; exact (hbot G hG).1,
                le_trans (hbot G hG).2 (le_trans hF₀size
                  (le_trans (Nat.le_mul_of_pos_right m hk1) (le_max_right 1 _)))⟩,
              hact, rfl⟩
          have heq_fn : (fun x => AltFormula.eval .or F₀ x) = hL.eval :=
            funext fun x => (hev x).symm
          rwa [heq_fn]
        rw [← hFeval]
        cases op
        · have hneg := hdo (AltFormula.neg F) (by rwa [AltFormula.size_neg])
            (altFormula_neg_bottomFanInAtMost hbf)
          have hfn : (fun x => AltFormula.eval .or (AltFormula.neg F) x) =
              fun x => !(AltFormula.eval .and F x) :=
            funext fun x => AltFormula.eval_neg F .and x
          rw [hfn, abs_prgBitExp_not] at hneg
          exact hneg
        · exact hdo F hFsize hbf
    · have hcast_eq : lyuAltFaninPRGSeedLen base n m d k epsInv =
          lyuAltAC0PRGSeedLen base n m d epsInv := by
        simp [lyuAltFaninPRGSeedLen, hk0, hkL]
      have hprg_eq : prgBitExp (lyuAltFaninPRG base n m d k epsInv) f =
          prgBitExp (lyuAltAC0PRG base n m d epsInv) f := by
        rw [prgBitExp_eq_avg, prgBitExp_eq_avg]
        let e : Assignment (lyuAltFaninPRGSeedLen base n m d k epsInv) ≃
            Assignment (lyuAltAC0PRGSeedLen base n m d epsInv) :=
          Equiv.arrowCongr (finCongr hcast_eq) (Equiv.refl Bool)
        rw [← Equiv.sum_comp e.symm]
        congr 1
        · rw [hcast_eq]
        · refine Finset.sum_congr rfl fun z _ => ?_
          have harg : lyuAltFaninPRG base n m d k epsInv (e.symm z) =
              lyuAltAC0PRG base n m d epsInv z := by
            unfold lyuAltFaninPRG
            simp only [hk0, hkL, ↓reduceDIte]
            congr 1
          rw [harg]
      rw [hprg_eq]
      exact lyuAltAC0PRG_fools base hbase n m d epsInv (by omega) heps1 f ⟨op, F, hFsize, hFeval⟩

/-- **Theorem 4 Seed-Length Bound over `Cslib.Circuits.Boolean.AltFormula` (Arbitrary `k : ℕ`)**:
for every `d ≥ 2`, there exists `C_d ≥ 1` such that for all `n ≤ m`, `2 ≤ m`, **every `k : ℕ`**,
and `1 ≤ epsInv`, `lyuAltFaninPRG` uses at most
`C_d * ((log₂ m)^2 + k * (log₂ m)^(d - 2)) * log₂(m / eps) * log₂(log₂ m)` seed bits. -/
theorem lyuAltFaninPRG_seed_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤
        C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2))
    (d : ℕ) (hd2 : 2 ≤ d) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n m k epsInv : ℕ), n ≤ m → 2 ≤ m → 1 ≤ epsInv →
        lyuAltFaninPRGSeedLen base n m d k epsInv ≤
          C_d * ((Nat.clog 2 (m + 2)) ^ 2 + k * (Nat.clog 2 (m + 2)) ^ (d - 2)) *
            Nat.clog 2 (m * epsInv + 2) *
            Nat.clog 2 (Nat.clog 2 (m + 2) + 2) := by
  rcases d with _ | _ | r
  · omega
  · omega
  · obtain ⟨C₁, hC₁, hfan⟩ := lyuFaninAC0PRG_seed_bound base C_base hbase_seed r
    obtain ⟨C₂, hC₂, hunb⟩ := lyuAltAC0PRG_seed_bound base C_base hbase_seed (r + 2) (by omega)
    let K_tr := max (3 ^ 2) (3 ^ r) * 5 * 4
    let C_d := max (C₁ * K_tr) C₂
    refine ⟨C_d, le_trans hC₂ (le_max_right _ _), ?_⟩
    intro n m k epsInv hnm hm2 heps1
    let L := Nat.clog 2 (m + 2)
    let E := Nat.clog 2 (m * epsInv + 2)
    let LL := Nat.clog 2 (L + 2)
    by_cases hk0 : k = 0
    · simp only [lyuAltFaninPRGSeedLen, hk0, ↓reduceIte]
      exact Nat.zero_le _
    · by_cases hkL : k ≤ L
      · have hkL' : k ≤ Nat.clog 2 (m + 2) := hkL
        simp only [lyuAltFaninPRGSeedLen, hk0, hkL', ↓reduceIte]
        have hk1 : 1 ≤ k := by omega
        have hmk_ge_n : n ≤ m * k := le_trans hnm (Nat.le_mul_of_pos_right m hk1)
        have hmk_ge2 : 2 ≤ m * k := le_trans hm2 (Nat.le_mul_of_pos_right m hk1)
        have hL_le_mk : k ≤ Nat.clog 2 (m * k + 2) :=
          le_trans hkL (Nat.clog_mono_right 2
            (Nat.add_le_add_right (Nat.le_mul_of_pos_right m hk1) 2))
        have h0 := hfan n (m * k) k epsInv hmk_ge_n hmk_ge2 heps1 hL_le_mk
        rw [max_eq_right hk1] at h0
        have hmk_pow : m * k ≤ (m + 2) ^ 2 := by
          have hL_le_m2 : L ≤ m + 2 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt Nat.lt_two_pow_self)
          have hk_m2 : k ≤ m + 2 := le_trans hkL hL_le_m2
          calc
            m * k ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) hk_m2
            _ = (m + 2) ^ 2 := (sq _).symm
        have hL2 : 2 ≤ L := two_le_clog2_add_two hm2
        have hLE : L ≤ E :=
          Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right m heps1) 2)
        have hE2 : 2 ≤ E := le_trans hL2 hLE
        have hcl1 : Nat.clog 2 (m * k + 2) ≤ 3 * L :=
          clog2_add_two_le_of_pow hm2 (by norm_num : 1 ≤ 2) hmk_pow
        have hcl3 : Nat.clog 2 (Nat.clog 2 (m * k + 2) + 2) ≤ 4 * LL := by
          refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
          have hL_pow : L + 2 ≤ 2 ^ LL := Nat.le_pow_clog (by norm_num) (L + 2)
          have h4_le : 4 * (L + 2) ≤ (L + 2) ^ 4 := by
            have h4 : 4 ≤ L + 2 := by omega
            have h1 : 4 * (L + 2) ≤ (L + 2) * (L + 2) := Nat.mul_le_mul_right _ h4
            have h2 : (L + 2) ^ 2 ≤ (L + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
            calc
              4 * (L + 2) ≤ (L + 2) ^ 2 := by rw [sq]; exact h1
              _ ≤ (L + 2) ^ 4 := h2
          calc
            Nat.clog 2 (m * k + 2) + 2 ≤ 3 * L + 2 := Nat.add_le_add_right hcl1 2
            _ ≤ 4 * (L + 2) := by omega
            _ ≤ (L + 2) ^ 4 := h4_le
            _ ≤ (2 ^ LL) ^ 4 := Nat.pow_le_pow_left hL_pow 4
            _ = 2 ^ (4 * LL) := by rw [← Nat.pow_mul, mul_comm]
        have hcl2 : Nat.clog 2 (m * k * epsInv + 2) ≤ 5 * E := by
          refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
          have hmk_2L : m * k ≤ 2 ^ (2 * L) := by
            calc
              m * k ≤ (m + 2) ^ 2 := hmk_pow
              _ ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) 2
              _ = 2 ^ (2 * L) := by rw [← Nat.pow_mul, mul_comm]
          have hmk_2E : m * k ≤ 2 ^ (2 * E) :=
            le_trans hmk_2L (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 hLE))
          have he_2E : epsInv ≤ 2 ^ E :=
            le_trans (le_trans (Nat.le_mul_of_pos_left epsInv (by omega)) (Nat.le_add_right _ 2))
              (Nat.le_pow_clog (by norm_num) _)
          have hpos : 2 ≤ m * k * epsInv := le_trans hmk_ge2 (Nat.le_mul_of_pos_right _ heps1)
          calc
            m * k * epsInv + 2 ≤ 2 * (m * k * epsInv) := by omega
            _ ≤ 2 ^ 1 * (2 ^ (2 * E) * 2 ^ E) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul hmk_2E he_2E)
            _ = 2 ^ (1 + (2 * E + E)) := by simp only [← Nat.pow_add]
            _ ≤ 2 ^ (5 * E) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hsum_le :
            (Nat.clog 2 (m * k + 2)) ^ 2 + k * (Nat.clog 2 (m * k + 2)) ^ r ≤
              max (3 ^ 2) (3 ^ r) * (L ^ 2 + k * L ^ r) := by
          have h1 : (Nat.clog 2 (m * k + 2)) ^ 2 ≤ max (3 ^ 2) (3 ^ r) * L ^ 2 := by
            calc
              (Nat.clog 2 (m * k + 2)) ^ 2 ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left hcl1 2
              _ = 3 ^ 2 * L ^ 2 := by rw [mul_pow]
              _ ≤ max (3 ^ 2) (3 ^ r) * L ^ 2 := Nat.mul_le_mul_right _ (le_max_left _ _)
          have h2 : k * (Nat.clog 2 (m * k + 2)) ^ r ≤ max (3 ^ 2) (3 ^ r) * (k * L ^ r) := by
            calc
              k * (Nat.clog 2 (m * k + 2)) ^ r ≤ k * (3 * L) ^ r :=
                  Nat.mul_le_mul_left k (Nat.pow_le_pow_left hcl1 r)
              _ = 3 ^ r * (k * L ^ r) := by rw [mul_pow]; ring
              _ ≤ max (3 ^ 2) (3 ^ r) * (k * L ^ r) := Nat.mul_le_mul_right _ (le_max_right _ _)
          rw [Nat.mul_add]
          exact Nat.add_le_add h1 h2
        calc
          lyuFaninAC0PRGSeedLen base n (m * k) r k epsInv
            ≤ C₁ * (max (3 ^ 2) (3 ^ r) * (L ^ 2 + k * L ^ r)) * (5 * E) * (4 * LL) :=
                le_trans h0 (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul_left C₁ hsum_le) hcl2) hcl3)
          _ = (C₁ * K_tr) * (L ^ 2 + k * L ^ r) * E * LL := by dsimp only [K_tr]; ring
          _ ≤ C_d * (L ^ 2 + k * L ^ r) * E * LL :=
                Nat.mul_le_mul_right LL (Nat.mul_le_mul_right E
                  (Nat.mul_le_mul_right _ (le_max_left _ _)))
      · have hkL' : ¬k ≤ Nat.clog 2 (m + 2) := hkL
        simp only [lyuAltFaninPRGSeedLen, hk0, hkL', ↓reduceIte]
        have h0 := hunb n m epsInv hnm hm2 heps1
        have hLk : L ^ (r + 1) ≤ L ^ 2 + k * L ^ r := by
          have h1 : L ^ (r + 1) = L * L ^ r := by rw [Nat.pow_succ, mul_comm]
          have h2 : L * L ^ r ≤ k * L ^ r := Nat.mul_le_mul_right _ (by omega)
          omega
        calc
          lyuAltAC0PRGSeedLen base n m (r + 2) epsInv
            ≤ C₂ * L ^ (r + 1) * E * LL := h0
          _ ≤ C_d * (L ^ 2 + k * L ^ r) * E * LL :=
              Nat.mul_le_mul_right LL (Nat.mul_le_mul_right E
                (Nat.mul_le_mul (le_max_right _ _) hLk))

/-! ### Bridge 2: General Unbounded Fan-In DAG `Cslib.Circuits.Circuit` (Theorems 1 and 3) -/

/-- Unfold every wire `w` of a `Program Unbounded.signature n g` into an `AC0Formula` of depth
`p.wireDepthsWith Unbounded.andOrCost w` and size at most `(n + g + 1) ^ depth`. -/
theorem unboundedProgram_wire_to_ac0 {n g : ℕ} (p : Program Unbounded.signature n g)
    (w : Wire n g) :
    ∃ F : AC0Formula n (p.wireDepthsWith Unbounded.andOrCost w),
      F.size ≤ (n + g + 1) ^ (p.wireDepthsWith Unbounded.andOrCost w) ∧
      ∀ x : Assignment n, F.eval x = p.trace Unbounded.interpretation x w := by
  classical
  refine p.wire_induction (P := fun w =>
      ∃ F : AC0Formula n (p.wireDepthsWith Unbounded.andOrCost w),
        F.size ≤ (n + g + 1) ^ (p.wireDepthsWith Unbounded.andOrCost w) ∧
        ∀ x : Assignment n, F.eval x = p.trace Unbounded.interpretation x w)
    (fun i => ?_) (fun k ih => ?_) w
  · refine ⟨AC0Base.lit (i, true), by simp, fun x => ?_⟩
    simp [Cslib.Logic.PL.Literal.eval, Program.trace]
  · set l := p.lines k
    set δ := p.depthsWith Unbounded.andOrCost k
    change ∃ F : AC0Formula n δ,
      F.size ≤ (n + g + 1) ^ δ ∧
      ∀ x : Assignment n, F.eval x = p.trace Unbounded.interpretation x (.gate k)
    cases hop : l.op with
    | not =>
      have ha0 : 0 < Unbounded.signature.Arity l.op := by simp [hop, Unbounded.signature]
      let a0 : Fin (Unbounded.signature.Arity l.op) := ⟨0, ha0⟩
      obtain ⟨F₀, hF₀size, hF₀eval⟩ := ih a0
      have hd_le : p.wireDepthsWith Unbounded.andOrCost (l.wires a0) ≤ δ := by
        have h := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k a0
        simpa [l, δ, hop] using h
      let F_lifted := negAC0Formula (ac0LiftTo hd_le F₀)
      refine ⟨F_lifted, ?_, fun x => ?_⟩
      · have hsz : F_lifted.size = F₀.size := by
          dsimp only [F_lifted]
          have hneg : ∀ {d : ℕ} (G : AC0Formula n d), (negAC0Formula G).size = G.size := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ihd =>
              intro G
              cases G with
              | base _ => rfl
              | bigOr cs =>
                change 1 + ((cs.map negAC0Formula).map AC0Formula.size).sum =
                  1 + (cs.map AC0Formula.size).sum
                rw [List.map_map]; congr 2; exact List.map_congr_left fun c _ => ihd c
              | bigAnd cs =>
                change 1 + ((cs.map negAC0Formula).map AC0Formula.size).sum =
                  1 + (cs.map AC0Formula.size).sum
                rw [List.map_map]; congr 2; exact List.map_congr_left fun c _ => ihd c
          rw [hneg, ac0LiftTo_size]
        rw [hsz]
        exact le_trans hF₀size (Nat.pow_le_pow_right (by omega) hd_le)
      · rw [p.trace_gate, Unbounded.interpretation_of_op_eq_not hop]
        dsimp only [F_lifted]
        rw [eval_negAC0Formula, ac0LiftTo_eval, hF₀eval x]
    | and ar =>
      have hδ1 : 1 ≤ δ := by
        have h := p.cost_le_depthsWith Unbounded.andOrCost k
        simpa [δ, l, hop] using h
      obtain ⟨δ', hδeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : δ ≠ 0)
      let S : Finset (Wire n g) := Finset.univ.image l.wires
      have hS_card : S.card ≤ n + g := by
        calc
          S.card ≤ Fintype.card (Wire n g) := Finset.card_le_univ S
          _ = n + g := Wire.card
      have hS_each : ∀ u ∈ S,
          ∃ F : AC0Formula n δ',
            F.size ≤ (n + g + 1) ^ δ' ∧
            ∀ x : Assignment n, F.eval x = p.trace Unbounded.interpretation x u := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
        obtain ⟨Fu, hFus, hFue⟩ := ih a
        have hdu : p.wireDepthsWith Unbounded.andOrCost (l.wires a) ≤ δ' := by
          have h := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
          change p.wireDepthsWith Unbounded.andOrCost (l.wires a) +
            Unbounded.andOrCost l.op ≤ δ at h
          rw [hop, Unbounded.andOrCost_and, hδeq] at h
          omega
        refine ⟨ac0LiftTo hdu Fu, ?_, fun x => by rw [ac0LiftTo_eval, hFue x]⟩
        rw [ac0LiftTo_size]
        exact le_trans hFus (Nat.pow_le_pow_right (by omega) hdu)
      let childOf (u : Wire n g) : AC0Formula n δ' :=
        if hu : u ∈ S then Classical.choose (hS_each u hu)
        else ac0LiftTo (Nat.zero_le δ') (AC0Base.const true)
      let children : List (AC0Formula n δ') := S.toList.map childOf
      let F_raw : AC0Formula n (δ' + 1) := AC0Layer.bigAnd children
      let F : AC0Formula n δ := hδeq.symm ▸ F_raw
      have hcast_sz : F.size = F_raw.size := by
        have hgen : ∀ {a b : ℕ} (heq : a = b) (G : AC0Formula n a), (heq ▸ G).size = G.size := by
          rintro a _ rfl G; rfl
        exact hgen hδeq.symm F_raw
      have hcast_ev : ∀ x, F.eval x = F_raw.eval x := by
        have hgen : ∀ {a b : ℕ} (heq : a = b) (G : AC0Formula n a) (x : Assignment n),
            (heq ▸ G).eval x = G.eval x := by
          rintro a _ rfl G x; rfl
        exact fun x => hgen hδeq.symm F_raw x
      refine ⟨F, ?_, fun x => ?_⟩
      · rw [hcast_sz, hδeq]
        change 1 + (children.map AC0Formula.size).sum ≤ (n + g + 1) ^ (δ' + 1)
        have hsum_le : (children.map AC0Formula.size).sum ≤ S.card * (n + g + 1) ^ δ' := by
          have hlen : S.toList.length = S.card := Finset.length_toList S
          rw [← hlen]
          have hall : ∀ us : List (Wire n g), (∀ u ∈ us, u ∈ S) →
              ((us.map childOf).map AC0Formula.size).sum ≤ us.length * (n + g + 1) ^ δ' := by
            intro us hus
            induction us with
            | nil => simp
            | cons u tl ihtl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
              have huS : u ∈ S := hus u List.mem_cons_self
              have hsz_u : (childOf u).size ≤ (n + g + 1) ^ δ' := by
                dsimp only [childOf]
                simp only [huS, ↓reduceDIte]
                exact (Classical.choose_spec (hS_each u huS)).1
              have htl := ihtl fun u' hu' => hus u' (List.mem_cons_of_mem u hu')
              omega
          exact hall S.toList (fun u hu => Finset.mem_toList.mp hu)
        have h1 : 1 ≤ (n + g + 1) ^ δ' := Nat.one_le_pow _ _ (by omega)
        calc
          1 + (children.map AC0Formula.size).sum
            ≤ (n + g + 1) ^ δ' + (n + g) * (n + g + 1) ^ δ' :=
              Nat.add_le_add h1 (le_trans hsum_le (Nat.mul_le_mul_right _ hS_card))
          _ = (n + g + 1) ^ (δ' + 1) := by rw [Nat.pow_succ]; ring
      · rw [hcast_ev, p.trace_gate]
        apply Bool.eq_iff_iff.mpr
        rw [Unbounded.interpretation_of_op_eq_and hop]
        change children.all (fun c => c.eval x) = true ↔ _
        dsimp only [children]
        rw [List.all_map, List.all_eq_true]
        constructor
        · intro hall a
          have huS : l.wires a ∈ S := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
          have h1 := hall (l.wires a) (Finset.mem_toList.mpr huS)
          simp only [Function.comp_apply, childOf, huS, ↓reduceDIte] at h1
          rwa [(Classical.choose_spec (hS_each (l.wires a) huS)).2 x] at h1
        · intro hall u hu
          have huS : u ∈ S := Finset.mem_toList.mp hu
          simp only [Function.comp_apply, childOf, huS, ↓reduceDIte]
          rw [(Classical.choose_spec (hS_each u huS)).2 x]
          rcases Finset.mem_image.mp huS with ⟨a, _, rfl⟩
          exact hall a
    | or ar =>
      have hδ1 : 1 ≤ δ := by
        have h := p.cost_le_depthsWith Unbounded.andOrCost k
        simpa [δ, l, hop] using h
      obtain ⟨δ', hδeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : δ ≠ 0)
      let S : Finset (Wire n g) := Finset.univ.image l.wires
      have hS_card : S.card ≤ n + g := by
        calc
          S.card ≤ Fintype.card (Wire n g) := Finset.card_le_univ S
          _ = n + g := Wire.card
      have hS_each : ∀ u ∈ S,
          ∃ F : AC0Formula n δ',
            F.size ≤ (n + g + 1) ^ δ' ∧
            ∀ x : Assignment n, F.eval x = p.trace Unbounded.interpretation x u := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
        obtain ⟨Fu, hFus, hFue⟩ := ih a
        have hdu : p.wireDepthsWith Unbounded.andOrCost (l.wires a) ≤ δ' := by
          have h := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
          change p.wireDepthsWith Unbounded.andOrCost (l.wires a) +
            Unbounded.andOrCost l.op ≤ δ at h
          rw [hop, Unbounded.andOrCost_or, hδeq] at h
          omega
        refine ⟨ac0LiftTo hdu Fu, ?_, fun x => by rw [ac0LiftTo_eval, hFue x]⟩
        rw [ac0LiftTo_size]
        exact le_trans hFus (Nat.pow_le_pow_right (by omega) hdu)
      let childOf (u : Wire n g) : AC0Formula n δ' :=
        if hu : u ∈ S then Classical.choose (hS_each u hu)
        else ac0LiftTo (Nat.zero_le δ') (AC0Base.const false)
      let children : List (AC0Formula n δ') := S.toList.map childOf
      let F_raw : AC0Formula n (δ' + 1) := AC0Layer.bigOr children
      let F : AC0Formula n δ := hδeq.symm ▸ F_raw
      have hcast_sz : F.size = F_raw.size := by
        have hgen : ∀ {a b : ℕ} (heq : a = b) (G : AC0Formula n a), (heq ▸ G).size = G.size := by
          rintro a _ rfl G; rfl
        exact hgen hδeq.symm F_raw
      have hcast_ev : ∀ x, F.eval x = F_raw.eval x := by
        have hgen : ∀ {a b : ℕ} (heq : a = b) (G : AC0Formula n a) (x : Assignment n),
            (heq ▸ G).eval x = G.eval x := by
          rintro a _ rfl G x; rfl
        exact fun x => hgen hδeq.symm F_raw x
      refine ⟨F, ?_, fun x => ?_⟩
      · rw [hcast_sz, hδeq]
        change 1 + (children.map AC0Formula.size).sum ≤ (n + g + 1) ^ (δ' + 1)
        have hsum_le : (children.map AC0Formula.size).sum ≤ S.card * (n + g + 1) ^ δ' := by
          have hlen : S.toList.length = S.card := Finset.length_toList S
          rw [← hlen]
          have hall : ∀ us : List (Wire n g), (∀ u ∈ us, u ∈ S) →
              ((us.map childOf).map AC0Formula.size).sum ≤ us.length * (n + g + 1) ^ δ' := by
            intro us hus
            induction us with
            | nil => simp
            | cons u tl ihtl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
              have huS : u ∈ S := hus u List.mem_cons_self
              have hsz_u : (childOf u).size ≤ (n + g + 1) ^ δ' := by
                dsimp only [childOf]
                simp only [huS, ↓reduceDIte]
                exact (Classical.choose_spec (hS_each u huS)).1
              have htl := ihtl fun u' hu' => hus u' (List.mem_cons_of_mem u hu')
              omega
          exact hall S.toList (fun u hu => Finset.mem_toList.mp hu)
        have h1 : 1 ≤ (n + g + 1) ^ δ' := Nat.one_le_pow _ _ (by omega)
        calc
          1 + (children.map AC0Formula.size).sum
            ≤ (n + g + 1) ^ δ' + (n + g) * (n + g + 1) ^ δ' :=
              Nat.add_le_add h1 (le_trans hsum_le (Nat.mul_le_mul_right _ hS_card))
          _ = (n + g + 1) ^ (δ' + 1) := by rw [Nat.pow_succ]; ring
      · rw [hcast_ev, p.trace_gate]
        apply Bool.eq_iff_iff.mpr
        rw [Unbounded.interpretation_of_op_eq_or hop]
        change children.any (fun c => c.eval x) = true ↔ _
        dsimp only [children]
        rw [List.any_map, List.any_eq_true]
        constructor
        · rintro ⟨u, hu, hcu⟩
          have huS : u ∈ S := Finset.mem_toList.mp hu
          simp only [Function.comp_apply, childOf, huS, ↓reduceDIte] at hcu
          rw [(Classical.choose_spec (hS_each u huS)).2 x] at hcu
          rcases Finset.mem_image.mp huS with ⟨a, _, rfl⟩
          exact ⟨a, hcu⟩
        · rintro ⟨a, ha⟩
          have huS : l.wires a ∈ S := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
          refine ⟨l.wires a, Finset.mem_toList.mpr huS, ?_⟩
          simp only [Function.comp_apply, childOf, huS, ↓reduceDIte]
          rwa [(Classical.choose_spec (hS_each (l.wires a) huS)).2 x]

/-- Every unbounded-fan-in DAG circuit `c : Circuit Unbounded.signature n 1` of `andOrCost`-depth
`≤ d` and size `≤ m` unfolds to an equivalent `AC0Formula n d` of size `≤ (n + m + 1)^d`. -/
theorem unboundedCircuit_to_ac0Formula {n m d : ℕ} (c : Circuit Unbounded.signature n 1)
    (hdepth : c.depthWith Unbounded.andOrCost ≤ d) (hsize : c.size ≤ m) :
    ∃ F : AC0Formula n d,
      F.size ≤ (n + m + 1) ^ d ∧
      ∀ x : Assignment n, F.eval x = c.eval Unbounded.interpretation x 0 := by
  obtain ⟨F₀, hF₀size, hF₀eval⟩ := unboundedProgram_wire_to_ac0 c.program (c.outputs 0)
  have hd_le : c.program.wireDepthsWith Unbounded.andOrCost (c.outputs 0) ≤ d :=
    le_trans (c.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0) hdepth
  refine ⟨ac0LiftTo hd_le F₀, ?_, fun x => ?_⟩
  · rw [ac0LiftTo_size]
    calc
      F₀.size ≤ (n + c.size + 1) ^ (c.program.wireDepthsWith Unbounded.andOrCost (c.outputs 0)) :=
          hF₀size
      _ ≤ (n + m + 1) ^ (c.program.wireDepthsWith Unbounded.andOrCost (c.outputs 0)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + m + 1) ^ d := Nat.pow_le_pow_right (by omega) hd_le
  · rw [ac0LiftTo_eval, hF₀eval x]
    rfl

/-- Seed length of Lyu's PRG on general unbounded-fan-in DAG circuits
`Circuit Unbounded.signature n 1` of `andOrCost`-depth `≤ d` and size `≤ m`. -/
@[expose] def lyuDagAC0PRGSeedLen (base : CNFPRGProvider) (n m d epsInv : ℕ) : ℕ :=
  lyuAC0PRGSeedLen base n ((n + m + 1) ^ d) d epsInv

/-- **Lyu's $\mathsf{AC}^0$ PRG over General Unbounded-Fan-In DAG Circuits (Theorem 1)**. -/
@[expose] noncomputable def lyuDagAC0PRG (base : CNFPRGProvider) (n m d epsInv : ℕ) :
    Assignment (lyuDagAC0PRGSeedLen base n m d epsInv) → Assignment n :=
  lyuAC0PRG base n ((n + m + 1) ^ d) d epsInv

/-- **Theorem 1 Correctness over General Unbounded-Fan-In DAG `Cslib.Circuits.Circuit`**:
for every valid `base : CNFPRGProvider`, `lyuDagAC0PRG base n m d epsInv` `(1 / epsInv)`-fools
every unbounded-fan-in DAG circuit `c : Circuit Unbounded.signature n 1` with
`c.depthWith Unbounded.andOrCost ≤ d` and `c.size ≤ m`. -/
theorem lyuDagAC0PRG_fools (base : CNFPRGProvider) (hbase : base.IsValid)
    (n m d epsInv : ℕ) (heps1 : 1 ≤ epsInv) :
    EpsFools (lyuDagAC0PRG base n m d epsInv)
      {f : BoolFunc n | ∃ c : Circuit Unbounded.signature n 1,
        c.depthWith Unbounded.andOrCost ≤ d ∧ c.size ≤ m ∧
        (fun x => c.eval Unbounded.interpretation x 0) = f}
      (1 / (epsInv : ℝ)) := by
  intro f hf
  rcases hf with ⟨c, hdepth, hsize, hceval⟩
  obtain ⟨F, hFsize, hFeval⟩ := unboundedCircuit_to_ac0Formula c hdepth hsize
  refine lyuAC0PRG_spec base hbase n ((n + m + 1) ^ d) d epsInv heps1 f ⟨F, hFsize, ?_⟩
  funext x
  rw [hFeval x, ← hceval]

/-- **Theorem 1 Seed-Length Bound over General Unbounded-Fan-In DAG `Cslib.Circuits.Circuit`**:
for every `d ≥ 2`, `lyuDagAC0PRG` achieves seed length
`O_d((log₂ m)^(d - 1) * log₂(m / eps) * log₂(log₂ m))`. -/
theorem lyuDagAC0PRG_seed_bound (base : CNFPRGProvider) (C_base : ℕ)
    (hbase_seed : ∀ n m e : ℕ, n ≤ m → 2 ≤ m → 1 ≤ e →
      base.seedLen n m e ≤
        C_base * Nat.clog 2 (m + 2) * Nat.clog 2 (m * e + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2))
    (d : ℕ) (hd2 : 2 ≤ d) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n m epsInv : ℕ), n ≤ m → 2 ≤ m → 1 ≤ epsInv →
        lyuDagAC0PRGSeedLen base n m d epsInv ≤
          C_d * (Nat.clog 2 (m + 2)) ^ (d - 1) *
            Nat.clog 2 (m * epsInv + 2) *
            Nat.clog 2 (Nat.clog 2 (m + 2) + 2) := by
  obtain ⟨C₀, hC₀, hsb⟩ := lyuAC0PRG_seed_bound base C_base hbase_seed d hd2
  let c := 2 * d
  let K := (c + 1) ^ (d - 1) * (c + 3) * (c + 2)
  refine ⟨C₀ * K, Nat.mul_pos hC₀ (by dsimp only [K, c]; positivity), ?_⟩
  intro n m epsInv hnm hm2 heps1
  let M := (n + m + 1) ^ d
  have hnM : n ≤ M := by
    dsimp only [M]
    exact le_trans (by omega : n ≤ n + m + 1) (Nat.le_self_pow (by omega) _)
  have hM2 : 2 ≤ M := by
    dsimp only [M]
    exact le_trans (by omega : 2 ≤ n + m + 1) (Nat.le_self_pow (by omega) _)
  have hMpow : M ≤ (m + 2) ^ c := by
    dsimp only [M, c]
    have hbase_le : n + m + 1 ≤ (m + 2) ^ 2 := by
      have hr : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
      omega
    calc
      (n + m + 1) ^ d ≤ ((m + 2) ^ 2) ^ d := Nat.pow_le_pow_left hbase_le d
      _ = (m + 2) ^ (2 * d) := (Nat.pow_mul _ 2 d).symm
  have h1 := hsb n M epsInv hnM hM2 heps1
  have h2 := seed_bound_poly_size_transfer d c (by dsimp only [c]; omega) hm2 heps1 hMpow
  calc
    lyuDagAC0PRGSeedLen base n m d epsInv
      ≤ C₀ * ((Nat.clog 2 (M + 2)) ^ (d - 1) * Nat.clog 2 (M * epsInv + 2) *
          Nat.clog 2 (Nat.clog 2 (M + 2) + 2)) := by
          simpa [lyuDagAC0PRGSeedLen, M, mul_assoc] using h1
    _ ≤ C₀ * (K * (Nat.clog 2 (m + 2)) ^ (d - 1) * Nat.clog 2 (m * epsInv + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2)) := Nat.mul_le_mul_left C₀ h2
    _ = C₀ * K * (Nat.clog 2 (m + 2)) ^ (d - 1) * Nat.clog 2 (m * epsInv + 2) *
          Nat.clog 2 (Nat.clog 2 (m + 2) + 2) := by ring

/-- **Unconditional $\mathsf{AC}^0$ PRG over General Unbounded-Fan-In DAG Circuits**:
instantiates `lyuDagAC0PRG` with `uncondPolarizedCNFPRG` under standard Lean axioms. -/
@[expose] noncomputable def lyuUncondDagAC0PRG (n m d epsInv : ℕ) :
    Assignment (lyuDagAC0PRGSeedLen uncondPolarizedCNFPRG n m d epsInv) → Assignment n :=
  lyuDagAC0PRG uncondPolarizedCNFPRG n m d epsInv

/-- Unconditional fooling of general unbounded-fan-in DAG circuits under standard Lean axioms. -/
theorem lyuUncondDagAC0PRG_fools (n m d epsInv : ℕ) (heps1 : 1 ≤ epsInv) :
    EpsFools (lyuUncondDagAC0PRG n m d epsInv)
      {f : BoolFunc n | ∃ c : Circuit Unbounded.signature n 1,
        c.depthWith Unbounded.andOrCost ≤ d ∧ c.size ≤ m ∧
        (fun x => c.eval Unbounded.interpretation x 0) = f}
      (1 / (epsInv : ℝ)) :=
  lyuDagAC0PRG_fools uncondPolarizedCNFPRG uncondPolarizedCNFPRG_isValid n m d epsInv heps1

/-- Explicit unconditional polylogarithmic seed bound `O_d((log₂ m)^(d + 1) * (log₂(m / eps))^2)`
for `lyuUncondDagAC0PRG` over general unbounded-fan-in DAG circuits. -/
theorem lyuUncondDagAC0PRG_seed_bound (d : ℕ) (hd2 : 2 ≤ d) :
    ∃ C_d : ℕ, 1 ≤ C_d ∧
      ∀ (n m epsInv : ℕ), n ≤ m → 2 ≤ m → 1 ≤ epsInv →
        lyuDagAC0PRGSeedLen uncondPolarizedCNFPRG n m d epsInv ≤
          C_d * (Nat.clog 2 (m + 2)) ^ (d + 1) * (Nat.clog 2 (m * epsInv + 2)) ^ 2 := by
  obtain ⟨C₀, hC₀, hsb⟩ := lyuUncondAC0PRG_seed_bound d hd2
  let c := 2 * d
  let K := (c + 1) ^ (d + 1) * (c + 3) ^ 2
  refine ⟨C₀ * K, Nat.mul_pos hC₀ (by dsimp only [K, c]; positivity), ?_⟩
  intro n m epsInv hnm hm2 heps1
  let M := (n + m + 1) ^ d
  have hnM : n ≤ M := le_trans (by omega : n ≤ n + m + 1) (Nat.le_self_pow (by omega) _)
  have hM2 : 2 ≤ M := le_trans (by omega : 2 ≤ n + m + 1) (Nat.le_self_pow (by omega) _)
  have hMpow : M ≤ (m + 2) ^ c := by
    dsimp only [M, c]
    have hbase_le : n + m + 1 ≤ (m + 2) ^ 2 := by
      have hr : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
      omega
    calc
      (n + m + 1) ^ d ≤ ((m + 2) ^ 2) ^ d := Nat.pow_le_pow_left hbase_le d
      _ = (m + 2) ^ (2 * d) := (Nat.pow_mul _ 2 d).symm
  have h1 := (hsb n M epsInv hnM hM2 heps1).2
  let L := Nat.clog 2 (m + 2)
  let E := Nat.clog 2 (m * epsInv + 2)
  have hL2 : 2 ≤ L := two_le_clog2_add_two hm2
  have hLE : L ≤ E :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.le_mul_of_pos_right m heps1) 2)
  have hE2 : 2 ≤ E := le_trans hL2 hLE
  have hcl1 : Nat.clog 2 (M + 2) ≤ (c + 1) * L :=
    clog2_add_two_le_of_pow hm2 (by dsimp only [c]; omega) hMpow
  have hcl2 : Nat.clog 2 (M * epsInv + 2) ≤ (c + 3) * E := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have hM_2L : M ≤ 2 ^ (c * L) := by
      calc
        M ≤ (m + 2) ^ c := hMpow
        _ ≤ (2 ^ L) ^ c := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) c
        _ = 2 ^ (c * L) := by rw [← Nat.pow_mul, mul_comm]
    have hM_2E : M ≤ 2 ^ (c * E) :=
      le_trans hM_2L (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left c hLE))
    have he_2E : epsInv ≤ 2 ^ E :=
      le_trans (le_trans (Nat.le_mul_of_pos_left epsInv (by omega)) (Nat.le_add_right _ 2))
        (Nat.le_pow_clog (by norm_num) _)
    have hpos : 2 ≤ M * epsInv := le_trans hM2 (Nat.le_mul_of_pos_right M heps1)
    calc
      M * epsInv + 2 ≤ 2 * (M * epsInv) := by omega
      _ ≤ 2 ^ 1 * (2 ^ (c * E) * 2 ^ E) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hM_2E he_2E)
      _ = 2 ^ (1 + (c * E + E)) := by simp only [← Nat.pow_add]
      _ ≤ 2 ^ ((c + 3) * E) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hr : (c + 3) * E = c * E + E + 2 * E := by ring
          omega
  calc
    lyuDagAC0PRGSeedLen uncondPolarizedCNFPRG n m d epsInv
      ≤ C₀ * ((c + 1) * L) ^ (d + 1) * ((c + 3) * E) ^ 2 :=
          le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hcl1 _))
            (Nat.pow_le_pow_left hcl2 2))
    _ = C₀ * K * L ^ (d + 1) * E ^ 2 := by dsimp only [K]; rw [mul_pow, mul_pow]; ring

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for the headline `AC0` PRG theorems, `CNFPRGProvider`,
`IsKWisePBounded`, `HasPartialDT`, `AltFormula`, and unbounded-fan-in DAG `Circuit` on non-constant
Boolean functions of `n = 2` variables (strictly excluding `0`, `1`, and constant functions). -/
theorem headline_nonvacuity_witness :
    (∃ base : CNFPRGProvider, base.IsValid) ∧
    (∃ (op : AltOp) (F : AltFormula 2 2),
      AltFormula.size F ≤ 3 ∧ AltFormula.BottomFanInAtMost 2 F ∧
      AltFormula.eval op F (fun _ => true) ≠ AltFormula.eval op F (fun _ => false)) ∧
    (∃ c : Circuit Unbounded.signature 2 1,
      c.depthWith Unbounded.andOrCost ≤ 2 ∧ c.size ≤ 2 ∧
      c.eval Unbounded.interpretation (fun _ => true) 0 ≠
        c.eval Unbounded.interpretation (fun _ => false) 0) ∧
    (IsKWisePBounded 2 ((1 / 2 : ℝ) ^ 2) (dyadicSubset 2 3)) ∧
    (HasPartialDT (n := 2) 1 1 [[[((0 : Fin 2), true), ((1 : Fin 2), true)]]]) := by
  refine ⟨⟨uncondPolarizedCNFPRG, uncondPolarizedCNFPRG_isValid⟩, ?_, ?_,
    dyadicSubset_isKWisePBounded 2 3 2, ?_⟩
  · refine ⟨.or, [[((0 : Fin 2), true), ((1 : Fin 2), true)]], ?_, ?_, ?_⟩
    · decide
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      simp [AltFormula.BottomFanInAtMost]
    · decide
  · let c : Circuit Unbounded.signature 2 1 :=
      Circuit.oneGate (σ := Unbounded.signature) (.and 2) (fun i => i)
    refine ⟨c, ?_, ?_, ?_⟩
    · simp only [c, Circuit.depthWith_le_iff]
      intro j
      fin_cases j
      decide
    · simp [c]
    · decide
  · refine ⟨.node (0 : Fin 2) (.leaf false) (.leaf true), by decide, ?_⟩
    intro leaf hleaf F hF
    simp only [List.mem_singleton] at hF
    subst hF
    simp only [dtLeaves_eq_aux, dtLeavesAux_node, dtLeavesAux_leaf, List.mem_append,
      List.mem_singleton] at hleaf
    rcases hleaf with rfl | rfl
    · have hcomp : (Cslib.DecisionTree.leaf false).Computes
          (restrictFunc (fun x : Assignment 2 =>
            Cslib.Logic.PL.DNF.eval x [[(0, true), (1, true)]])
            (Function.update (fun _ => none) 0 (some false))) := by
        intro x
        simp [restrictFunc_eval, Cslib.Logic.PL.DNF.eval, Cslib.Logic.PL.Term.eval,
          Cslib.Logic.PL.Literal.eval]
      exact le_trans (Cslib.DecisionTree.complexity_le_depth hcomp) (by decide)
    · have hcomp : (Cslib.DecisionTree.node (1 : Fin 2) (.leaf false) (.leaf true)).Computes
          (restrictFunc (fun x : Assignment 2 =>
            Cslib.Logic.PL.DNF.eval x [[(0, true), (1, true)]])
            (Function.update (fun _ => none) 0 (some true))) := by
        intro x
        cases h1 : x 1 <;>
          simp [restrictFunc_eval, Cslib.Logic.PL.DNF.eval, Cslib.Logic.PL.Term.eval,
            Cslib.Logic.PL.Literal.eval, h1]
      exact le_trans (Cslib.DecisionTree.complexity_le_depth hcomp) (by decide)

end Papers.arxiv_2301_10102
