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

public import Papers.arxiv_2301_10102.MultiSwitchingRefutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ajtai-Wigderson Template and Layered Alternating Formulas

Formalizes:
- The Ajtai-Wigderson iterative-restriction PRG template (Section 2.1):
  `ajtaiWigdersonRestr`, `ajtaiWigdersonIterPRG`, and `ajtaiWigdersonIterPRG_fools`.
- Layered alternating formulas (`LayeredStep`, `LayeredFormula n m`) above bottom DNF layers,
  their gate count `nodeCount`, bottom DNF list `bottomDNFs`, depth-reducing collapse operation
  `LayeredFormula.collapse`, and depth-preserving translation `ac0ToLayered` from `AC0Formula`.
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Ajtai-Wigderson (§2.1) Iterative-Restriction PRG Template -/

/-- `R`-round Ajtai-Wigderson iterative restriction generator (Section 2.1): composes `R`
independent pseudorandom restrictions. -/
@[expose] def ajtaiWigdersonRestr {n sStep : ℕ}
    (stepRestr : Assignment sStep → Restriction n) :
    (R : ℕ) → Assignment (sStep * R) → Restriction n
  | 0, _ => fun _ => none
  | R + 1, seed =>
    let pair := splitAddSeed (sStep * R) sStep seed
    compRestr (ajtaiWigdersonRestr stepRestr R pair.1) (stepRestr pair.2)

/-- Complete Ajtai-Wigderson PRG after `R` iterative restriction rounds, filling surviving
unfixed coordinates with `false`. -/
@[expose] def ajtaiWigdersonIterPRG {n sStep : ℕ}
    (stepRestr : Assignment sStep → Restriction n) (R : ℕ) :
    Assignment (sStep * R) → Assignment n :=
  fun seed => (ajtaiWigdersonRestr stepRestr R seed).fill (fun _ => false)

/-- **Ajtai-Wigderson Iterative-Restriction Hybrid Bound (Section 2.1)**:
if `C : Set (BoolFunc n)` is closed under restrictions, each single step fools `C` within
`epsStep`, and after `R` rounds the probability of leaving any coordinate free is at most
`epsCov`, then `ajtaiWigdersonIterPRG stepRestr R` `(R * epsStep + epsCov)`-fools `C`. -/
theorem ajtaiWigdersonIterPRG_fools {n sStep : ℕ}
    {stepRestr : Assignment sStep → Restriction n} {C : Set (BoolFunc n)}
    (hclosed : ∀ f ∈ C, ∀ ρ : Restriction n, restrictFunc f ρ ∈ C)
    {epsStep epsCov : ℝ}
    (hstep : ∀ f ∈ C,
      |((1 / (2 ^ sStep : ℝ)) *
          ∑ u : Assignment sStep, unifBitExp (restrictFunc f (stepRestr u))) -
        unifBitExp f| ≤ epsStep)
    (R : ℕ)
    (hcov : ((Finset.univ.filter fun seed : Assignment (sStep * R) =>
        (ajtaiWigdersonRestr stepRestr R seed).free.Nonempty).card : ℝ) /
      (2 ^ (sStep * R) : ℝ) ≤ epsCov) :
    EpsFools (ajtaiWigdersonIterPRG stepRestr R) C ((R : ℝ) * epsStep + epsCov) := by
  have hiter : ∀ (r : ℕ) (f : BoolFunc n), f ∈ C →
      |((1 / (2 ^ (sStep * r) : ℝ)) *
          ∑ seed : Assignment (sStep * r),
            unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr r seed))) -
        unifBitExp f| ≤ (r : ℝ) * epsStep := by
    intro r
    induction r with
    | zero =>
      intro f _
      simp only [Nat.mul_zero, pow_zero, div_self (by norm_num : (1 : ℝ) ≠ 0), one_mul,
        Nat.cast_zero, zero_mul]
      have hcard0 : (Finset.univ : Finset (Assignment 0)).card = 1 := by
        simp
      obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard0
      rw [hz₀, Finset.sum_singleton]
      have hnone : restrictFunc f (ajtaiWigdersonRestr stepRestr 0 z₀) = f := by
        funext x; rfl
      rw [hnone, sub_self, abs_zero]
    | succ r ihr =>
      intro f hf
      have hbij :
          (∑ seed : Assignment (sStep * (r + 1)),
              unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr (r + 1) seed))) =
            ∑ pair : Assignment (sStep * r) × Assignment sStep,
              unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr (r + 1)
                ((splitAddSeed (sStep * r) sStep).symm pair))) :=
        (Equiv.sum_comp (splitAddSeed (sStep * r) sStep).symm _).symm
      have hsum_split :
          ((1 / (2 ^ (sStep * (r + 1)) : ℝ)) *
              ∑ seed : Assignment (sStep * (r + 1)),
                unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr (r + 1) seed))) =
            (1 / (2 ^ (sStep * r) : ℝ)) *
              ∑ prev : Assignment (sStep * r),
                ((1 / (2 ^ sStep : ℝ)) *
                  ∑ step : Assignment sStep,
                    unifBitExp (restrictFunc
                      (restrictFunc f (ajtaiWigdersonRestr stepRestr r prev))
                      (stepRestr step))) := by
        rw [hbij, Fintype.sum_prod_type, Nat.mul_succ, pow_add, ← one_div_mul_one_div,
          mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun prev _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun step _ => ?_
        dsimp only [ajtaiWigdersonRestr]
        rw [Equiv.apply_symm_apply, restrictFunc_compRestr]
      rw [hsum_split]
      set M_r : ℝ := (1 / (2 ^ (sStep * r) : ℝ)) *
        ∑ prev : Assignment (sStep * r),
          unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr r prev))
      have hdiff1 :
          |((1 / (2 ^ (sStep * r) : ℝ)) *
              ∑ prev : Assignment (sStep * r),
                ((1 / (2 ^ sStep : ℝ)) *
                  ∑ step : Assignment sStep,
                    unifBitExp (restrictFunc
                      (restrictFunc f (ajtaiWigdersonRestr stepRestr r prev))
                      (stepRestr step)))) - M_r| ≤ epsStep := by
        dsimp only [M_r]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ (sStep * r) : ℝ))]
        calc
          (1 / (2 ^ (sStep * r) : ℝ)) *
              |∑ prev : Assignment (sStep * r),
                (((1 / (2 ^ sStep : ℝ)) *
                    ∑ step : Assignment sStep,
                      unifBitExp (restrictFunc
                        (restrictFunc f (ajtaiWigdersonRestr stepRestr r prev))
                        (stepRestr step))) -
                  unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr r prev)))|
            ≤ (1 / (2 ^ (sStep * r) : ℝ)) *
                ∑ _prev : Assignment (sStep * r), epsStep :=
              mul_le_mul_of_nonneg_left
                (le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun prev _ =>
                    hstep _ (hclosed f hf (ajtaiWigdersonRestr stepRestr r prev))))
                (by positivity)
          _ = epsStep := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              have hp : (2 ^ (sStep * r) : ℝ) ≠ 0 := by positivity
              field_simp [hp]
      have hdiff2 := ihr f hf
      have htri := abs_sub_le
        ((1 / (2 ^ (sStep * r) : ℝ)) *
          ∑ prev : Assignment (sStep * r),
            ((1 / (2 ^ sStep : ℝ)) *
              ∑ step : Assignment sStep,
                unifBitExp (restrictFunc
                  (restrictFunc f (ajtaiWigdersonRestr stepRestr r prev))
                  (stepRestr step))))
        M_r (unifBitExp f)
      push_cast
      linarith
  intro f hf
  set M_R : ℝ := (1 / (2 ^ (sStep * R) : ℝ)) *
    ∑ seed : Assignment (sStep * R),
      unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr R seed))
  have hcov_err : |prgBitExp (ajtaiWigdersonIterPRG stepRestr R) f - M_R| ≤ epsCov := by
    rw [prgBitExp_eq_avg]
    unfold ajtaiWigdersonIterPRG
    dsimp only [M_R]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ (sStep * R) : ℝ))]
    have hper_seed : ∀ seed : Assignment (sStep * R),
        |(if f ((ajtaiWigdersonRestr stepRestr R seed).fill (fun _ => false)) then (1 : ℝ) else 0) -
          unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr R seed))| ≤
        if (ajtaiWigdersonRestr stepRestr R seed).free.Nonempty then 1 else 0 := by
      intro seed
      set ρ := ajtaiWigdersonRestr stepRestr R seed
      by_cases hne : ρ.free.Nonempty
      · simp only [hne, ↓reduceIte]
        have hub := unifBitExp_bounds (restrictFunc f ρ)
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      · simp only [hne, ↓reduceIte]
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hconst : restrictFunc f ρ = fun _ => f (ρ.fill (fun _ => false)) := by
          funext y
          rw [restrictFunc_eval]
          congr 1
          funext i
          cases hρi : ρ i with
          | some b => simp [Cslib.BitString.PartialAssignment.fill, hρi]
          | none =>
            exfalso
            have hm : i ∈ ρ.free := Cslib.BitString.PartialAssignment.mem_free.mpr hρi
            rw [hne] at hm; exact Finset.notMem_empty i hm
        rw [hconst, unifBitExp_eq_avg]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
        have hc : (1 / (2 ^ n : ℝ)) *
            ((2 ^ n : ℝ) * if f (ρ.fill fun _ => false) then (1 : ℝ) else 0) =
            if f (ρ.fill fun _ => false) then 1 else 0 := by
          field_simp [h2n]
        rw [hc, sub_self, abs_zero]
    calc
      (1 / (2 ^ (sStep * R) : ℝ)) *
          |∑ seed : Assignment (sStep * R),
            ((if f ((ajtaiWigdersonRestr stepRestr R seed).fill (fun _ => false))
              then (1 : ℝ) else 0) -
              unifBitExp (restrictFunc f (ajtaiWigdersonRestr stepRestr R seed)))|
        ≤ (1 / (2 ^ (sStep * R) : ℝ)) *
            ∑ seed : Assignment (sStep * R),
              if (ajtaiWigdersonRestr stepRestr R seed).free.Nonempty then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left
            (le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun seed _ => hper_seed seed))
            (by positivity)
      _ = ((Finset.univ.filter fun seed : Assignment (sStep * R) =>
            (ajtaiWigdersonRestr stepRestr R seed).free.Nonempty).card : ℝ) /
          (2 ^ (sStep * R) : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          ring
      _ ≤ epsCov := hcov
  have htri := abs_sub_le (prgBitExp (ajtaiWigdersonIterPRG stepRestr R) f) M_R (unifBitExp f)
  have hit := hiter R f hf
  linarith

/-! ### Layered Alternating Formulas Above Bottom DNFs -/

/-- One alternating OR-of-negations layer over child type `α`, or a direct bottom `DNF n`. -/
inductive LayeredStep (n : ℕ) (α : Type) : Type
  | dnf (G : DNF n)
  | orNeg (cs : List α)

/-- `m`-layer alternating formula above bottom `DNF n` gates (`m = 0` is a single `DNF n`). -/
@[expose] def LayeredFormula (n : ℕ) : ℕ → Type
  | 0 => DNF n
  | m + 1 => LayeredStep n (LayeredFormula n m)

/-- Evaluate a `LayeredFormula n m` on `x : Assignment n`. -/
@[expose] def LayeredFormula.eval {n : ℕ} : {m : ℕ} → LayeredFormula n m → Assignment n → Bool
  | 0, G, x => Cslib.Logic.PL.DNF.eval x G
  | _ + 1, .dnf G, x => Cslib.Logic.PL.DNF.eval x G
  | _ + 1, .orNeg cs, x => cs.any (fun c => !(LayeredFormula.eval c x))

/-- Bottom-DNF leaf count (`≥ 1`) of a `LayeredFormula n m`. -/
@[expose] def LayeredFormula.nodeCount {n : ℕ} : {m : ℕ} → LayeredFormula n m → ℕ
  | 0, _ => 1
  | _ + 1, .dnf _ => 1
  | _ + 1, .orNeg cs => max 1 (cs.map LayeredFormula.nodeCount).sum

/-- List of all bottom `DNF n` subformulas of a `LayeredFormula n m`. -/
@[expose] def LayeredFormula.bottomDNFs {n : ℕ} : {m : ℕ} → LayeredFormula n m → List (DNF n)
  | 0, G => [G]
  | _ + 1, .dnf G => [G]
  | _ + 1, .orNeg cs => cs.flatMap LayeredFormula.bottomDNFs

/-- Bottom DNFs of a depth-`0` `LayeredFormula`. -/
@[simp] theorem LayeredFormula.bottomDNFs_zero {n : ℕ} (G : DNF n) :
    LayeredFormula.bottomDNFs (m := 0) G = [G] := rfl

/-- Bottom DNFs of a `.dnf` node. -/
@[simp] theorem LayeredFormula.bottomDNFs_dnf {n m : ℕ} (G : DNF n) :
    LayeredFormula.bottomDNFs (m := m + 1) (.dnf G) = [G] := rfl

/-- Bottom DNFs of an `.orNeg` node. -/
@[simp] theorem LayeredFormula.bottomDNFs_orNeg {n m : ℕ} (cs : List (LayeredFormula n m)) :
    LayeredFormula.bottomDNFs (m := m + 1) (.orNeg cs) =
      cs.flatMap LayeredFormula.bottomDNFs := rfl

/-- Every `LayeredFormula n m` has at most `F.nodeCount` bottom DNFs. -/
theorem LayeredFormula.length_bottomDNFs_le_nodeCount {n : ℕ} :
    ∀ {m : ℕ} (F : LayeredFormula n m), F.bottomDNFs.length ≤ F.nodeCount
  | 0, _ => le_rfl
  | _ + 1, .dnf _ => le_rfl
  | m + 1, .orNeg cs => by
    change (cs.flatMap (@LayeredFormula.bottomDNFs n m)).length ≤
      max 1 (cs.map (@LayeredFormula.nodeCount n m)).sum
    refine le_trans ?_ (le_max_right 1 _)
    rw [List.length_flatMap]
    induction cs with
    | nil => exact le_rfl
    | cons c tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (LayeredFormula.length_bottomDNFs_le_nodeCount c) ih

/-- Collapse the bottom two layers of a `LayeredFormula n (m + 1)` using decision trees
`collapsed : DNF n → DecisionTree n` replacing each bottom DNF. -/
@[expose] def LayeredFormula.collapse {n : ℕ} (collapsed : DNF n → DecisionTree n) :
    {m : ℕ} → LayeredFormula n (m + 1) → LayeredFormula n m
  | 0, .dnf G => dtFalsePaths (dtNeg (collapsed G))
  | 0, .orNeg cs => cs.flatMap fun G => dtFalsePaths (collapsed G)
  | _ + 1, .dnf G => .dnf (dtFalsePaths (dtNeg (collapsed G)))
  | _ + 1, .orNeg cs => .orNeg (cs.map (LayeredFormula.collapse collapsed))

/-- Collapse of a depth-`1` `.dnf` node. -/
@[simp] theorem LayeredFormula.collapse_zero_dnf {n : ℕ} (collapsed : DNF n → DecisionTree n)
    (G : DNF n) :
    LayeredFormula.collapse collapsed (m := 0) (.dnf G) = dtFalsePaths (dtNeg (collapsed G)) := rfl

/-- Collapse of a depth-`1` `.orNeg` node. -/
@[simp] theorem LayeredFormula.collapse_zero_orNeg {n : ℕ} (collapsed : DNF n → DecisionTree n)
    (cs : List (DNF n)) :
    LayeredFormula.collapse collapsed (m := 0) (.orNeg cs) =
      cs.flatMap fun G => dtFalsePaths (collapsed G) := rfl

/-- Collapse of a higher-depth `.dnf` node. -/
@[simp] theorem LayeredFormula.collapse_succ_dnf {n m : ℕ} (collapsed : DNF n → DecisionTree n)
    (G : DNF n) :
    LayeredFormula.collapse collapsed (m := m + 1) (.dnf G) =
      .dnf (dtFalsePaths (dtNeg (collapsed G))) := rfl

/-- Collapse of a higher-depth `.orNeg` node. -/
@[simp] theorem LayeredFormula.collapse_succ_orNeg {n m : ℕ} (collapsed : DNF n → DecisionTree n)
    (cs : List (LayeredFormula n (m + 1))) :
    LayeredFormula.collapse collapsed (m := m + 1) (.orNeg cs) =
      .orNeg (cs.map (LayeredFormula.collapse collapsed)) := rfl

/-- Specification of `LayeredFormula.collapse`: preserves restricted evaluation, does not
increase `nodeCount`, and yields bottom DNFs of width at most `ℓ`. -/
theorem LayeredFormula.collapse_spec {n ℓ : ℕ} (collapsed : DNF n → DecisionTree n)
    (ρ : Restriction n) :
    ∀ {m : ℕ} (F : LayeredFormula n (m + 1)),
      (∀ G ∈ F.bottomDNFs,
        (collapsed G).eval = restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ ∧
        (collapsed G).depth ≤ ℓ) →
      (∀ x : Assignment n, (F.collapse collapsed).eval x = restrictFunc F.eval ρ x) ∧
      (F.collapse collapsed).nodeCount ≤ F.nodeCount ∧
      ∀ H ∈ (F.collapse collapsed).bottomDNFs, H.WidthAtMost ℓ := by
  intro m
  induction m with
  | zero =>
    intro step hG
    cases step with
    | dnf G =>
      obtain ⟨hev, hd⟩ := hG G (List.mem_singleton_self G)
      refine ⟨fun x => ?_, le_rfl, ?_⟩
      · change Cslib.Logic.PL.DNF.eval x (dtFalsePaths (dtNeg (collapsed G))) =
          Cslib.Logic.PL.DNF.eval (ρ.fill x) G
        rw [eval_dtFalsePaths, eval_dtNeg, Bool.not_not, congrFun hev x]
        rfl
      · intro H hH
        change H ∈ [dtFalsePaths (dtNeg (collapsed G))] at hH
        rw [List.mem_singleton] at hH
        subst hH
        intro T hT
        have hw := widthAtMost_dtFalsePaths (dtNeg (collapsed G)) T hT
        rw [depth_dtNeg] at hw
        exact le_trans hw hd
    | orNeg cs =>
      let gs : List (DNF n) := cs
      have hgs : ∀ G ∈ gs,
          (collapsed G).eval = restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ ∧
          (collapsed G).depth ≤ ℓ := by
        intro G hGm
        refine hG G ?_
        change G ∈ gs.flatMap (fun D => [D])
        exact List.mem_flatMap.mpr ⟨G, hGm, List.mem_singleton_self G⟩
      refine ⟨fun x => ?_, le_max_left 1 _, ?_⟩
      · change Cslib.Logic.PL.DNF.eval x (gs.flatMap fun G => dtFalsePaths (collapsed G)) =
          gs.any (fun G => !(Cslib.Logic.PL.DNF.eval (ρ.fill x) G))
        apply Bool.eq_iff_iff.mpr
        rw [Cslib.Logic.PL.DNF.eval_eq_true_iff, List.any_eq_true]
        constructor
        · rintro ⟨T, hT, hTe⟩
          rcases List.mem_flatMap.mp hT with ⟨G, hGm, hTG⟩
          have hd_true : Cslib.Logic.PL.DNF.eval x (dtFalsePaths (collapsed G)) = true :=
            (Cslib.Logic.PL.DNF.eval_eq_true_iff x _).mpr ⟨T, hTG, hTe⟩
          rw [eval_dtFalsePaths, congrFun (hgs G hGm).1 x] at hd_true
          exact ⟨G, hGm, hd_true⟩
        · rintro ⟨G, hGm, hGe⟩
          have hd_true : Cslib.Logic.PL.DNF.eval x (dtFalsePaths (collapsed G)) = true := by
            rw [eval_dtFalsePaths, congrFun (hgs G hGm).1 x]
            exact hGe
          rcases (Cslib.Logic.PL.DNF.eval_eq_true_iff x _).mp hd_true with ⟨T, hTG, hTe⟩
          exact ⟨T, List.mem_flatMap.mpr ⟨G, hGm, hTG⟩, hTe⟩
      · intro H hH
        change H ∈ [gs.flatMap fun G => dtFalsePaths (collapsed G)] at hH
        rw [List.mem_singleton] at hH
        subst hH
        intro T hT
        rcases List.mem_flatMap.mp hT with ⟨G, hGm, hTG⟩
        exact le_trans (widthAtMost_dtFalsePaths (collapsed G) T hTG) (hgs G hGm).2
  | succ m ih =>
    intro step hG
    cases step with
    | dnf G =>
      obtain ⟨hev, hd⟩ := hG G (List.mem_singleton_self G)
      refine ⟨fun x => ?_, le_rfl, ?_⟩
      · change Cslib.Logic.PL.DNF.eval x (dtFalsePaths (dtNeg (collapsed G))) =
          Cslib.Logic.PL.DNF.eval (ρ.fill x) G
        rw [eval_dtFalsePaths, eval_dtNeg, Bool.not_not, congrFun hev x]
        rfl
      · intro H hH
        change H ∈ [dtFalsePaths (dtNeg (collapsed G))] at hH
        rw [List.mem_singleton] at hH
        subst hH
        intro T hT
        have hw := widthAtMost_dtFalsePaths (dtNeg (collapsed G)) T hT
        rw [depth_dtNeg] at hw
        exact le_trans hw hd
    | orNeg cs =>
      have hchildren : ∀ c ∈ cs, ∀ G ∈ c.bottomDNFs,
          (collapsed G).eval = restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ ∧
          (collapsed G).depth ≤ ℓ := by
        intro c hc G hGc
        refine hG G ?_
        change G ∈ cs.flatMap LayeredFormula.bottomDNFs
        exact List.mem_flatMap.mpr ⟨c, hc, hGc⟩
      refine ⟨fun x => ?_, ?_, ?_⟩
      · change (cs.map (LayeredFormula.collapse collapsed)).any (fun c => !(c.eval x)) =
          cs.any (fun c => !(c.eval (ρ.fill x)))
        rw [List.any_map]
        clear hG
        induction cs with
        | nil => rfl
        | cons c tl ihl =>
          simp only [List.any_cons, Function.comp_apply,
            (ih c (hchildren c List.mem_cons_self)).1 x]
          congr 1
          exact ihl (fun c' hc' => hchildren c' (List.mem_cons_of_mem c hc'))
      · change max 1 ((cs.map (LayeredFormula.collapse collapsed)).map
            LayeredFormula.nodeCount).sum ≤
          max 1 (cs.map LayeredFormula.nodeCount).sum
        refine max_le_max_left 1 ?_
        rw [List.map_map]
        clear hG
        induction cs with
        | nil => exact le_rfl
        | cons c tl ihl =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          exact Nat.add_le_add (ih c (hchildren c List.mem_cons_self)).2.1
            (ihl (fun c' hc' => hchildren c' (List.mem_cons_of_mem c hc')))
      · intro H hH
        change H ∈ (cs.map (LayeredFormula.collapse collapsed)).flatMap
            LayeredFormula.bottomDNFs at hH
        rcases List.mem_flatMap.mp hH with ⟨c', hc', hHc'⟩
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact (ih c (hchildren c hc)).2.2 H hHc'

/-! ### Translating `AC0Formula n (m + 1)` into `LayeredFormula n m` -/

/-- Convert a base leaf `AC0Base n` to a width-`≤ 1` `DNF n`. -/
@[expose] def baseToDNF1 {n : ℕ} : AC0Base n → DNF n
  | .const false => []
  | .const true => [[]]
  | .lit l => [[l]]

/-- `baseToDNF1` on `const false`. -/
@[simp] theorem baseToDNF1_const_false {n : ℕ} : baseToDNF1 (n := n) (.const false) = [] := rfl

/-- `baseToDNF1` on `const true`. -/
@[simp] theorem baseToDNF1_const_true {n : ℕ} : baseToDNF1 (n := n) (.const true) = [[]] := rfl

/-- `baseToDNF1` on a literal. -/
@[simp] theorem baseToDNF1_lit {n : ℕ} (l : Literal n) : baseToDNF1 (.lit l) = [[l]] := rfl

/-- Evaluation preservation of `baseToDNF1`. -/
theorem eval_baseToDNF1 {n : ℕ} (b : AC0Base n) (x : Assignment n) :
    Cslib.Logic.PL.DNF.eval x (baseToDNF1 b) = b.eval x := by
  cases b with
  | const c => cases c <;> rfl
  | lit l => simp [baseToDNF1, Cslib.Logic.PL.DNF.eval, Cslib.Logic.PL.Term.eval]

/-- Every `baseToDNF1 b` has width at most `1`. -/
theorem widthAtMost_baseToDNF1 {n : ℕ} (b : AC0Base n) : (baseToDNF1 b).WidthAtMost 1 := by
  intro T hT
  cases b with
  | const c =>
    cases c
    · cases hT
    · simp only [baseToDNF1, List.mem_singleton] at hT; subst hT; simp
  | lit l =>
    simp only [baseToDNF1, List.mem_singleton] at hT; subst hT; simp

/-- Negated base leaf embedded into `LayeredFormula n m`. -/
@[expose] def ac0NegLeaf {n : ℕ} : (m : ℕ) → AC0Base n → LayeredFormula n m
  | 0, b => baseToDNF1 (negAC0Base b)
  | _ + 1, b => .dnf (baseToDNF1 (negAC0Base b))

/-- Bottom DNFs of `ac0NegLeaf m b`. -/
@[simp] theorem ac0NegLeaf_bottomDNFs {n : ℕ} (m : ℕ) (b : AC0Base n) :
    (ac0NegLeaf m b).bottomDNFs = [baseToDNF1 (negAC0Base b)] := by
  cases m <;> rfl

/-- Specification of `ac0NegLeaf`: evaluates to `!(b.eval x)`, `nodeCount = 1`, width `≤ 1`. -/
theorem ac0NegLeaf_spec {n : ℕ} (m : ℕ) (b : AC0Base n) :
    (∀ x : Assignment n, (ac0NegLeaf m b).eval x = !(b.eval x)) ∧
    (ac0NegLeaf m b).nodeCount = 1 ∧
    (∀ G ∈ (ac0NegLeaf m b).bottomDNFs, G.WidthAtMost 1) := by
  cases m with
  | zero =>
    refine ⟨fun x => by rw [← eval_negAC0Base]; exact eval_baseToDNF1 _ x, rfl, ?_⟩
    intro G hG
    change G ∈ [baseToDNF1 (negAC0Base b)] at hG
    rw [List.mem_singleton] at hG
    subst hG
    exact widthAtMost_baseToDNF1 _
  | succ _ =>
    refine ⟨fun x => by rw [← eval_negAC0Base]; exact eval_baseToDNF1 _ x, rfl, ?_⟩
    intro G hG
    change G ∈ [baseToDNF1 (negAC0Base b)] at hG
    rw [List.mem_singleton] at hG
    subst hG
    exact widthAtMost_baseToDNF1 _

/-- Lift a `LayeredFormula n m` to `LayeredFormula n (m + 1)` preserving semantics and structure. -/
@[expose] def widenLayered {n : ℕ} : {m : ℕ} → LayeredFormula n m → LayeredFormula n (m + 1)
  | 0, G => .dnf G
  | _ + 1, .dnf G => .dnf G
  | _ + 1, .orNeg cs => .orNeg (cs.map widenLayered)

/-- `widenLayered` preserves evaluation, `nodeCount`, and `bottomDNFs`. -/
theorem widenLayered_spec {n : ℕ} :
    ∀ {m : ℕ} (F : LayeredFormula n m),
      (∀ x : Assignment n, (widenLayered F).eval x = F.eval x) ∧
      (widenLayered F).nodeCount = F.nodeCount ∧
      (widenLayered F).bottomDNFs = F.bottomDNFs := by
  intro m
  induction m with
  | zero => intro G; exact ⟨fun _ => rfl, rfl, rfl⟩
  | succ m ih =>
    intro step
    cases step with
    | dnf G => exact ⟨fun _ => rfl, rfl, rfl⟩
    | orNeg cs =>
      refine ⟨fun x => ?_, ?_, ?_⟩
      · change (cs.map widenLayered).any (fun c => !(c.eval x)) = cs.any (fun c => !(c.eval x))
        rw [List.any_map]
        induction cs with
        | nil => rfl
        | cons c tl ihl => simp only [List.any_cons, Function.comp_apply, (ih c).1 x, ihl]
      · change max 1 ((cs.map widenLayered).map LayeredFormula.nodeCount).sum =
          max 1 (cs.map LayeredFormula.nodeCount).sum
        rw [List.map_map]
        congr 2
        exact List.map_congr_left fun c _ => (ih c).2.1
      · change (cs.map widenLayered).flatMap LayeredFormula.bottomDNFs =
          cs.flatMap LayeredFormula.bottomDNFs
        induction cs with
        | nil => rfl
        | cons c tl ihl => simp only [List.map_cons, List.flatMap_cons, (ih c).2.2, ihl]

/-- Helper turning a child `c : AC0Formula n (m + 1)` into a list of `LayeredFormula n m` whose
`orNeg` disjunction evaluates to `c.eval`. -/
@[expose] def ac0ChildToList {n : ℕ} :
    (m : ℕ) → (AC0Formula n (m + 1) → Bool × LayeredFormula n m) →
      AC0Formula n (m + 1) → List (LayeredFormula n m)
  | 0, rec, c =>
    let res := rec c
    if res.1 then
      [res.2]
    else
      match c with
      | .base b => [baseToDNF1 (negAC0Base b)]
      | .bigOr bs => bs.map fun b => baseToDNF1 (negAC0Base b)
      | .bigAnd _ => [res.2]
  | _ + 1, rec, c =>
    let res := rec c
    if res.1 then
      [res.2]
    else
      match res.2 with
      | .dnf G => [.dnf G]
      | .orNeg sub_cs => sub_cs.map widenLayered

/-- Translate `AC0Formula n (m + 1)` into `(isNeg, L : LayeredFormula n m)` with width-`≤ 1`
bottom DNFs and `L.nodeCount ≤ F.leafSize`. -/
@[expose] def ac0ToLayered {n : ℕ} :
    (m : ℕ) → AC0Formula n (m + 1) → Bool × LayeredFormula n m
  | 0, .base b => (false, baseToDNF1 b)
  | 0, .bigOr bs => (false, bs.flatMap baseToDNF1)
  | 0, .bigAnd bs => (true, (bs.map negAC0Base).flatMap baseToDNF1)
  | m + 1, .base b => (false, .orNeg [ac0NegLeaf m b])
  | m + 1, .bigOr cs => (false, .orNeg (cs.flatMap (ac0ChildToList m (ac0ToLayered m))))
  | m + 1, .bigAnd cs =>
    (true, .orNeg ((cs.map negAC0Formula).flatMap (ac0ChildToList m (ac0ToLayered m))))

/-- For `m + 1`, `(ac0ToLayered (m + 1) F).2` is always an `orNeg` node. -/
theorem ac0ToLayered_succ_is_orNeg {n : ℕ} (m : ℕ) (F : AC0Formula n (m + 2)) :
    ∃ sub_cs : List (LayeredFormula n m), (ac0ToLayered (m + 1) F).2 = .orNeg sub_cs := by
  cases F with
  | base b => exact ⟨[ac0NegLeaf m b], rfl⟩
  | bigOr cs => exact ⟨cs.flatMap (ac0ChildToList m (ac0ToLayered m)), rfl⟩
  | bigAnd cs => exact ⟨(cs.map negAC0Formula).flatMap (ac0ChildToList m (ac0ToLayered m)), rfl⟩

/-- Specification of `ac0ToLayered`: exact evaluation up to outer sign `res.1`,
`nodeCount ≤ leafSize`, and all bottom DNFs have width `≤ 1`. -/
theorem ac0ToLayered_spec {n : ℕ} :
    ∀ (m : ℕ) (F : AC0Formula n (m + 1)),
      let res := ac0ToLayered m F
      (∀ x : Assignment n, F.eval x = if res.1 then !(res.2.eval x) else res.2.eval x) ∧
      res.2.nodeCount ≤ F.leafSize ∧
      (∀ G ∈ res.2.bottomDNFs, G.WidthAtMost 1) := by
  have hflat_eval : ∀ (bs : List (AC0Base n)) (x : Assignment n),
      Cslib.Logic.PL.DNF.eval x (bs.flatMap baseToDNF1) = bs.any (fun b => b.eval x) := by
    intro bs x
    apply Bool.eq_iff_iff.mpr
    rw [Cslib.Logic.PL.DNF.eval_eq_true_iff, List.any_eq_true]
    constructor
    · rintro ⟨T, hT, hTe⟩
      rcases List.mem_flatMap.mp hT with ⟨b, hb, hTb⟩
      refine ⟨b, hb, ?_⟩
      rw [← eval_baseToDNF1 b x, Cslib.Logic.PL.DNF.eval_eq_true_iff]
      exact ⟨T, hTb, hTe⟩
    · rintro ⟨b, hb, hbe⟩
      rw [← eval_baseToDNF1 b x, Cslib.Logic.PL.DNF.eval_eq_true_iff] at hbe
      rcases hbe with ⟨T, hTb, hTe⟩
      exact ⟨T, List.mem_flatMap.mpr ⟨b, hb, hTb⟩, hTe⟩
  have hflat_w : ∀ bs : List (AC0Base n), DNF.WidthAtMost (bs.flatMap baseToDNF1) 1 := by
    intro bs T hT
    rcases List.mem_flatMap.mp hT with ⟨b, _, hTb⟩
    exact widthAtMost_baseToDNF1 b T hTb
  intro m
  induction m with
  | zero =>
    intro F
    cases F with
    | base b =>
      refine ⟨fun x => ?_, le_rfl, ?_⟩
      · simp only [ac0ToLayered, Bool.false_eq_true, ↓reduceIte]
        exact (eval_baseToDNF1 b x).symm
      · intro G hG
        change G ∈ [baseToDNF1 b] at hG
        rw [List.mem_singleton] at hG
        subst hG
        exact widthAtMost_baseToDNF1 b
    | bigOr bs =>
      refine ⟨fun x => ?_, le_max_left 1 _, ?_⟩
      · simp only [ac0ToLayered, Bool.false_eq_true, ↓reduceIte]
        exact (hflat_eval bs x).symm
      · intro G hG
        change G ∈ [bs.flatMap baseToDNF1] at hG
        rw [List.mem_singleton] at hG
        subst hG
        exact hflat_w bs
    | bigAnd bs =>
      let bs0 : List (AC0Base n) := bs
      refine ⟨fun x => ?_, le_max_left 1 _, ?_⟩
      · simp only [ac0ToLayered, ↓reduceIte]
        change bs0.all (fun b => b.eval x) =
          !(Cslib.Logic.PL.DNF.eval x ((bs0.map negAC0Base).flatMap baseToDNF1))
        rw [hflat_eval, List.any_map]
        induction bs0 with
        | nil => rfl
        | cons b tl ihl =>
          simp only [List.all_cons, List.any_cons, Function.comp_apply, eval_negAC0Base,
            Bool.not_or, Bool.not_not, ihl]
      · intro G hG
        change G ∈ [(bs0.map negAC0Base).flatMap baseToDNF1] at hG
        rw [List.mem_singleton] at hG
        subst hG
        exact hflat_w _
  | succ m ih =>
    have hchild : ∀ c : AC0Formula n (m + 1),
        (∀ x : Assignment n,
          (ac0ChildToList m (ac0ToLayered m) c).any (fun w => !(w.eval x)) = c.eval x) ∧
        ((ac0ChildToList m (ac0ToLayered m) c).map LayeredFormula.nodeCount).sum ≤ c.leafSize ∧
        (∀ w ∈ ac0ChildToList m (ac0ToLayered m) c, ∀ G ∈ w.bottomDNFs, G.WidthAtMost 1) := by
      intro c
      obtain ⟨hev, hcnt, hw⟩ := ih c
      cases m with
      | zero =>
        dsimp only [ac0ChildToList]
        cases hneg : (ac0ToLayered 0 c).1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases c with
          | base b =>
            dsimp only
            refine ⟨fun x => ?_, le_rfl, ?_⟩
            · change (!(Cslib.Logic.PL.DNF.eval x (baseToDNF1 (negAC0Base b))) || false) = b.eval x
              rw [Bool.or_false, eval_baseToDNF1, eval_negAC0Base, Bool.not_not]
            · intro w hw0 G hG
              let w0 : DNF n := w
              have hw1 : w0 = baseToDNF1 (negAC0Base b) := List.mem_singleton.mp hw0
              change G ∈ [w0] at hG
              rw [hw1, List.mem_singleton] at hG; subst hG
              exact widthAtMost_baseToDNF1 _
          | bigOr bs =>
            dsimp only
            let bs0 : List (AC0Base n) := bs
            refine ⟨fun x => ?_, ?_, ?_⟩
            · change (bs0.map fun b => baseToDNF1 (negAC0Base b)).any
                  (fun G => !(Cslib.Logic.PL.DNF.eval x G)) =
                bs0.any (fun b => b.eval x)
              rw [List.any_map]
              induction bs0 with
              | nil => rfl
              | cons b tl ihl =>
                simp only [List.any_cons, Function.comp_apply, eval_baseToDNF1, eval_negAC0Base,
                  Bool.not_not, ihl]
            · change ((bs0.map fun b => baseToDNF1 (negAC0Base b)).map
                  (fun _ : DNF n => (1 : ℕ))).sum ≤
                max 1 (bs0.map fun _ : AC0Base n => (1 : ℕ)).sum
              rw [List.map_map]
              exact le_max_right 1 _
            · intro w hw0 G hG
              rcases List.mem_map.mp hw0 with ⟨b, _, rfl⟩
              change G ∈ [baseToDNF1 (negAC0Base b)] at hG
              rw [List.mem_singleton] at hG; subst hG
              exact widthAtMost_baseToDNF1 _
          | bigAnd bs =>
            simp [ac0ToLayered] at hneg
        · simp only [↓reduceIte]
          refine ⟨fun x => ?_, ?_, ?_⟩
          · simp only [List.any_cons, List.any_nil, Bool.or_false]
            have hx := hev x
            simp only [hneg, ↓reduceIte] at hx
            exact hx.symm
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact hcnt
          · intro w hw0 G hG
            simp only [List.mem_singleton] at hw0; subst hw0
            exact hw G hG
      | succ m' =>
        dsimp only [ac0ChildToList]
        cases hneg : (ac0ToLayered (m' + 1) c).1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨sub_cs, hsub⟩ := ac0ToLayered_succ_is_orNeg m' c
          rw [hsub]
          refine ⟨fun x => ?_, ?_, ?_⟩
          · rw [List.any_map]
            have hx := hev x
            simp only [hneg, Bool.false_eq_true, ↓reduceIte, hsub] at hx
            rw [hx]
            change (sub_cs.any (fun u => !((widenLayered u).eval x))) =
              sub_cs.any (fun u => !(u.eval x))
            clear hsub hx hev hcnt hw hneg ih
            induction sub_cs with
            | nil => rfl
            | cons u tl ihl =>
              simp only [List.any_cons, (widenLayered_spec u).1 x, ihl]
          · rw [List.map_map]
            have hsum_eq : (sub_cs.map (LayeredFormula.nodeCount ∘ widenLayered)).sum =
                (sub_cs.map LayeredFormula.nodeCount).sum := by
              congr 1
              exact List.map_congr_left fun u _ => (widenLayered_spec u).2.1
            rw [hsum_eq]
            rw [hsub] at hcnt
            exact le_trans (le_max_right 1 _) hcnt
          · intro w hw0 G hG
            rcases List.mem_map.mp hw0 with ⟨u, hu, rfl⟩
            rw [(widenLayered_spec u).2.2] at hG
            refine hw G ?_
            rw [hsub]
            exact List.mem_flatMap.mpr ⟨u, hu, hG⟩
        · simp only [↓reduceIte]
          refine ⟨fun x => ?_, ?_, ?_⟩
          · simp only [List.any_cons, List.any_nil, Bool.or_false]
            have hx := hev x
            simp only [hneg, ↓reduceIte] at hx
            exact hx.symm
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact hcnt
          · intro w hw0 G hG
            simp only [List.mem_singleton] at hw0; subst hw0
            exact hw G hG
    have hlist : ∀ cs : List (AC0Formula n (m + 1)),
        (∀ x : Assignment n,
          (cs.flatMap (ac0ChildToList m (ac0ToLayered m))).any (fun w => !(w.eval x)) =
            cs.any (fun c => c.eval x)) ∧
        max 1 ((cs.flatMap (ac0ChildToList m (ac0ToLayered m))).map
            LayeredFormula.nodeCount).sum ≤
          max 1 (cs.map (@AC0Formula.leafSize n (m + 1))).sum ∧
        (∀ G ∈ (cs.flatMap (ac0ChildToList m (ac0ToLayered m))).flatMap
            LayeredFormula.bottomDNFs, G.WidthAtMost 1) := by
      intro cs
      refine ⟨fun x => ?_, max_le_max_left 1 ?_, ?_⟩
      · induction cs with
        | nil => rfl
        | cons c tl ihl =>
          simp only [List.flatMap_cons, List.any_append, List.any_cons, (hchild c).1 x, ihl]
      · induction cs with
        | nil => exact le_rfl
        | cons c tl ihl =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hchild c).2.1 ihl
      · intro G hG
        rcases List.mem_flatMap.mp hG with ⟨w, hw0, hGw⟩
        rcases List.mem_flatMap.mp hw0 with ⟨c, _, hwc⟩
        exact (hchild c).2.2 w hwc G hGw
    intro F
    cases F with
    | base b =>
      obtain ⟨hev, hcnt, hw⟩ := ac0NegLeaf_spec m b
      refine ⟨fun x => ?_, ?_, ?_⟩
      · simp only [ac0ToLayered, Bool.false_eq_true, ↓reduceIte]
        change AC0Base.eval b x = [ac0NegLeaf m b].any (fun w => !(w.eval x))
        simp only [List.any_cons, List.any_nil, Bool.or_false, hev x, Bool.not_not]
      · change max 1 ([ac0NegLeaf m b].map LayeredFormula.nodeCount).sum ≤ 1
        simp [hcnt]
      · intro G hG
        change G ∈ [ac0NegLeaf m b].flatMap LayeredFormula.bottomDNFs at hG
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hG
        exact hw G hG
    | bigOr cs =>
      obtain ⟨hev, hcnt, hw⟩ := hlist cs
      refine ⟨fun x => ?_, hcnt, hw⟩
      simp only [ac0ToLayered, Bool.false_eq_true, ↓reduceIte]
      exact (hev x).symm
    | bigAnd cs =>
      obtain ⟨hev, hcnt, hw⟩ := hlist (cs.map negAC0Formula)
      refine ⟨fun x => ?_, ?_, hw⟩
      · simp only [ac0ToLayered, ↓reduceIte]
        change cs.all (fun c => c.eval x) =
          !(((cs.map negAC0Formula).flatMap (ac0ChildToList m (ac0ToLayered m))).any
            (fun w => !(w.eval x)))
        rw [hev x, List.any_map]
        clear hev hcnt hw hlist hchild ih
        induction cs with
        | nil => rfl
        | cons c tl ihl =>
          simp only [List.all_cons, List.any_cons, Function.comp_apply, eval_negAC0Formula,
            Bool.not_or, Bool.not_not, ihl]
      · have hmap_eq : ((cs.map negAC0Formula).map (@AC0Formula.leafSize n (m + 1))) =
            cs.map (@AC0Formula.leafSize n (m + 1)) := by
          rw [List.map_map]
          exact List.map_congr_left fun c _ => leafSize_negAC0Formula c
        rw [hmap_eq] at hcnt
        exact hcnt

private theorem list_sum_map_one {α : Type*} (l : List α) :
    (l.map fun _ => (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- Total bottom DNF term count of `(ac0ToLayered m F).2` is at most `AC0Formula.leafSize F`. -/
theorem ac0ToLayered_bottom_length_sum_le {n : ℕ} :
    ∀ (m : ℕ) (F : AC0Formula n (m + 1)),
      (((ac0ToLayered m F).2.bottomDNFs).map List.length).sum ≤ AC0Formula.leafSize F := by
  have hbase1_len : ∀ b : AC0Base n, (baseToDNF1 b).length ≤ 1 := by
    intro b
    cases b with
    | const c => cases c <;> simp [baseToDNF1]
    | lit _ => simp [baseToDNF1]
  have hflat_len : ∀ bs : List (AC0Base n), (bs.flatMap baseToDNF1).length ≤ bs.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b tl ihl =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hbase1_len b
      omega
  intro m
  induction m with
  | zero =>
    intro F
    cases F with
    | base b =>
      change (baseToDNF1 b).length + 0 ≤ 1
      have h1 := hbase1_len b
      omega
    | bigOr cs =>
      let bs : List (AC0Base n) := cs
      change ((bs.flatMap baseToDNF1).length + 0) ≤
        max 1 (bs.map fun _ : AC0Base n => (1 : ℕ)).sum
      rw [add_zero, list_sum_map_one]
      exact le_trans (hflat_len bs) (Nat.le_max_right 1 _)
    | bigAnd cs =>
      let bs : List (AC0Base n) := cs
      change (((bs.map negAC0Base).flatMap baseToDNF1).length + 0) ≤
        max 1 (bs.map fun _ : AC0Base n => (1 : ℕ)).sum
      rw [add_zero, list_sum_map_one]
      exact le_trans (hflat_len (bs.map negAC0Base))
        (by rw [List.length_map]; exact Nat.le_max_right 1 _)
  | succ m ih =>
    let childToList := ac0ChildToList m (@ac0ToLayered n m)
    have hchild_len : ∀ c : AC0Formula n (m + 1),
        (((childToList c).flatMap LayeredFormula.bottomDNFs).map List.length).sum ≤
          AC0Formula.leafSize c := by
      intro c
      have ihc := ih c
      cases m with
      | zero =>
        dsimp only [childToList, ac0ChildToList]
        split_ifs with hneg
        · simpa using ihc
        · cases c with
          | base b =>
            change ((baseToDNF1 (negAC0Base b)).length + 0) ≤ 1
            rw [add_zero]
            exact hbase1_len (negAC0Base b)
          | bigOr bs =>
            let bs0 : List (AC0Base n) := bs
            change (((bs0.map fun b => baseToDNF1 (negAC0Base b)).flatMap
                fun G : DNF n => [G]).map List.length).sum ≤
              max 1 (bs0.map fun _ : AC0Base n => (1 : ℕ)).sum
            refine le_trans ?_ (Nat.le_max_right 1 _)
            clear ih ihc hneg
            induction bs0 with
            | nil => simp
            | cons b tl ihl =>
              simp only [List.map_cons, List.flatMap_cons, List.singleton_append, List.sum_cons]
              have h1 := hbase1_len (negAC0Base b)
              omega
          | bigAnd _ => simpa using ihc
      | succ m' =>
        dsimp only [childToList, ac0ChildToList]
        split_ifs with hneg
        · simpa using ihc
        · obtain ⟨sub_cs, hsub⟩ := ac0ToLayered_succ_is_orNeg m' c
          rw [hsub] at ihc ⊢
          have hflat_eq :
              ((sub_cs.map (@widenLayered n m')).flatMap LayeredFormula.bottomDNFs) =
              sub_cs.flatMap LayeredFormula.bottomDNFs := by
            clear ih ihc hneg hsub
            induction sub_cs with
            | nil => rfl
            | cons u tl ihl =>
              simp only [List.map_cons, List.flatMap_cons, (widenLayered_spec u).2.2, ihl]
          rw [hflat_eq]
          exact ihc
    have hlist_len : ∀ cs : List (AC0Formula n (m + 1)),
        (((cs.flatMap childToList).flatMap LayeredFormula.bottomDNFs).map List.length).sum ≤
          max 1 (cs.map (@AC0Formula.leafSize n (m + 1))).sum := by
      intro cs
      refine le_trans ?_ (Nat.le_max_right 1 _)
      induction cs with
      | nil => simp
      | cons c tl ihl =>
        rw [List.flatMap_cons, List.flatMap_append, List.map_append, List.sum_append]
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hchild_len c) ihl
    intro F
    cases F with
    | base b =>
      change ((([ac0NegLeaf m b]).flatMap LayeredFormula.bottomDNFs).map List.length).sum ≤ 1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hb_eq : LayeredFormula.bottomDNFs (ac0NegLeaf m b) = [baseToDNF1 (negAC0Base b)] := by
        cases m <;> rfl
      rw [hb_eq]
      simpa using hbase1_len (negAC0Base b)
    | bigOr cs =>
      exact hlist_len cs
    | bigAnd cs =>
      have hl := hlist_len (cs.map negAC0Formula)
      rw [List.map_map] at hl
      have hmap_eq : cs.map (AC0Formula.leafSize ∘ @negAC0Formula n (m + 1)) =
          cs.map (@AC0Formula.leafSize n (m + 1)) :=
        List.map_congr_left fun c _ => leafSize_negAC0Formula c
      rw [hmap_eq] at hl
      exact hl

end Papers.arxiv_2301_10102
