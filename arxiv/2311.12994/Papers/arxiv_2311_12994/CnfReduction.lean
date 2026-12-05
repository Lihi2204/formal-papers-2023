module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Kilian Risse, "Sum-of-Squares
   Lower Bounds for the Minimum Circuit Size Problem", arXiv:2311.12994,
   https://arxiv.org/abs/2311.12994. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12994.CnfEncoding
public import Papers.arxiv_2311_12994.GeneralLowerBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Sum-of-Squares Degree Reduction from the 4-CNF Encoding

This module proves Proposition A.1 (`prop:cnf-poly`, `cnf-encoding.tex:104-265`) of Per Austrin and
Kilian Risse, *"Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem"*
(arXiv:2311.12994): any degree-`d` Sum-of-Squares refutation of Razborov's 4-CNF encoding
`Circuit_s^CNF(f)` yields a degree-`(d + 7)` (and degree-`≤ 8 * d`) Sum-of-Squares refutation of
the polynomial system `Circuit_s(f)`, implying an `Ω_ε(s^{1-ε})` Sum-of-Squares degree lower bound
for `Circuit_s^CNF(f)` via Theorem 1.1.

## Main results

* `Papers.«arxiv-2311.12994».cnf_to_poly_degree_reduction`: Proposition A.1 (`prop:cnf-poly`).
* `Papers.«arxiv-2311.12994».cnf_main_degree_lower_bound`: `Ω_ε(s^{1-ε})` SoS degree lower bound
  for `Circuit_s^CNF(f)`.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Appendix A.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.Circuits MvPolynomial PaperLib PaperLib.ProofComplexity

/-! ### Nullstellensatz Derivability Helpers for `Circuit_s(f)` -/

private theorem ns_axiom {σ : Type*} {F : List (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p ∈ F) (hd : p.totalDegree ≤ d) : NsDerivableInDegree F p d :=
  NsDerivableInDegree.of_list [(1, p)]
    (fun pr h ↦ by obtain rfl := List.mem_singleton.mp h; simpa using ⟨hp, hd⟩)
    (by simp)

private theorem ns_mul_axiom {σ : Type*} {F : List (MvPolynomial σ ℝ)}
    (q : MvPolynomial σ ℝ) {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p ∈ F) (hd : (q * p).totalDegree ≤ d) : NsDerivableInDegree F (q * p) d :=
  NsDerivableInDegree.of_list [(q, p)]
    (fun pr h ↦ by obtain rfl := List.mem_singleton.mp h; exact ⟨hp, hd⟩)
    (by simp)

private theorem ns_sub {σ : Type*} {F : List (MvPolynomial σ ℝ)} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : NsDerivableInDegree F p d) (hq : NsDerivableInDegree F q d) :
    NsDerivableInDegree F (p - q) d := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

private theorem ns_mono {σ : Type*} {F : List (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    {d₁ d₂ : ℕ} (h : NsDerivableInDegree F p d₁) (hd : d₁ ≤ d₂) : NsDerivableInDegree F p d₂ := by
  obtain ⟨m, heq, hdeg⟩ := h
  exact ⟨m, heq, fun i ↦ (hdeg i).trans hd⟩

private theorem ns_mul_left {σ : Type*} {F : List (MvPolynomial σ ℝ)}
    {p q : MvPolynomial σ ℝ} {d₁ d₂ : ℕ}
    (hq : q.totalDegree ≤ d₁) (hp : NsDerivableInDegree F p d₂) :
    NsDerivableInDegree F (q * p) (d₁ + d₂) :=
  ns_mono (hp.mul_left q) (Nat.add_le_add_right hq d₂)

private theorem td_add {σ : Type*} {a b : MvPolynomial σ ℝ} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) : (a + b).totalDegree ≤ d :=
  (totalDegree_add a b).trans (max_le ha hb)

private theorem td_sub {σ : Type*} {a b : MvPolynomial σ ℝ} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) : (a - b).totalDegree ≤ d :=
  (totalDegree_sub a b).trans (max_le ha hb)

private theorem td_mul {σ : Type*} {a b : MvPolynomial σ ℝ} {d₁ d₂ : ℕ}
    (ha : a.totalDegree ≤ d₁) (hb : b.totalDegree ≤ d₂) : (a * b).totalDegree ≤ d₁ + d₂ :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

private theorem td_sum_le_of_forall {σ ι : Type*} (S : Finset ι) (g : ι → MvPolynomial σ ℝ)
    {d : ℕ} (hg : ∀ i ∈ S, (g i).totalDegree ≤ d) : (∑ i ∈ S, g i).totalDegree ≤ d :=
  totalDegree_finsetSum_le hg

private theorem td_cvar {n s : ℕ} (w : CircuitVar n s) : (cvar w).totalDegree ≤ 1 :=
  totalDegree_var_le _

private theorem td_cbar {n s : ℕ} (w : CircuitVar n s) : (cbar w).totalDegree ≤ 1 :=
  totalDegree_var_le _

private theorem td_boolConst {σ : Type*} (b : Bool) :
    (boolConst b : MvPolynomial σ ℝ).totalDegree ≤ 0 := by
  cases b <;> simp [boolConst]

private theorem mem_cf_struct {n s : ℕ} {f : BitString n → Bool}
    {p : MvPolynomial (Lit (CircuitVar n s)) ℝ} (hp : p ∈ circuitStructAxioms n s) :
    p ∈ circuitFormula s f := by simp [circuitFormula_eq_append, hp]

private theorem mem_cf_eval {n s : ℕ} {f : BitString n → Bool}
    {p : MvPolynomial (Lit (CircuitVar n s)) ℝ} (hp : p ∈ circuitEvalAxioms n s) :
    p ∈ circuitFormula s f := by simp [circuitFormula_eq_append, hp]

private theorem mem_cf_bool {n s : ℕ} {f : BitString n → Bool} (l : Lit (CircuitVar n s)) :
    boolAxiom ℝ l ∈ circuitFormula s f := by
  simp [circuitFormula_eq_append, boolAxiom_mem_twinBoolAxioms]

private theorem mem_cf_compl {n s : ℕ} {f : BitString n → Bool} (w : CircuitVar n s) :
    (1 - cvar w - cbar w) ∈ circuitFormula s f := by
  simp [circuitFormula_eq_append, cvar_eq_X, cbar_eq_X, complAxiom_mem_twinBoolAxioms]

private theorem mem_cf_isInput_mul {n s : ℕ} {f : BitString n → Bool} (v : Fin s) (a : Bool)
    {i j : Fin n} (hij : i < j) :
    cvar (.isInput v a i) * cvar (.isInput v a j) ∈ circuitFormula s f := by
  refine mem_cf_struct ?_
  simp only [circuitStructAxioms_eq_append, List.mem_append]; left; right
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
    ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩⟩⟩⟩

private theorem mem_cf_isGate_mul {n s : ℕ} {f : BitString n → Bool} (v : Fin s) (a : Bool)
    {u u' : Fin v.val} (hu : u < u') :
    cvar (.isGate v a u) * cvar (.isGate v a u') ∈ circuitFormula s f := by
  refine mem_cf_struct ?_
  simp only [circuitStructAxioms_eq_append, List.mem_append]; right
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
    ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
      List.mem_flatMap.mpr ⟨u', List.mem_finRange u', by simp [hu]⟩⟩⟩⟩

/-! #### Proof of Proposition A.1 (`prop:cnf-poly`) -/

/-- Linear extension-variable elimination substitution `ρ` (`cnf-encoding.tex:143-152`): leaves base
literals fixed, replaces `IsInput^≤(v, a, i)` by `∑_{j ≤ i} IsInput(v, a, j)` and
`IsGate^≤(v, a, u)` by `∑_{w ≤ u} IsGate(v, a, w)`, and sends barred extension variables to
`1 - ρ(·)`. -/
private noncomputable def cnfExtSubst {n s : ℕ} :
    Lit (CnfCircuitVar n s) → MvPolynomial (Lit (CircuitVar n s)) ℝ
  | (.base w, b) => X (w, b)
  | (.isInputLE v a i, false) => ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)
  | (.isInputLE v a i, true) => 1 - ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)
  | (.isGateLE v a u, false) => ∑ w ∈ Finset.univ.filter (· ≤ u), cvar (.isGate v a w)
  | (.isGateLE v a u, true) => 1 - ∑ w ∈ Finset.univ.filter (· ≤ u), cvar (.isGate v a w)

private theorem td_one {σ : Type*} {d : ℕ} : (1 : MvPolynomial σ ℝ).totalDegree ≤ d := by simp

private theorem aeval_cl₁ {n s : ℕ} (l₁ : Lit (CnfCircuitVar n s)) :
    aeval cnfExtSubst (cnfClausePoly [l₁]) = 1 - cnfExtSubst l₁ := by
  simp [cnfClausePoly_eq_prod]

private theorem aeval_cl₂ {n s : ℕ} (l₁ l₂ : Lit (CnfCircuitVar n s)) :
    aeval cnfExtSubst (cnfClausePoly [l₁, l₂]) = (1 - cnfExtSubst l₁) * (1 - cnfExtSubst l₂) := by
  simp [cnfClausePoly_eq_prod]

private theorem aeval_cl₃ {n s : ℕ} (l₁ l₂ l₃ : Lit (CnfCircuitVar n s)) :
    aeval cnfExtSubst (cnfClausePoly [l₁, l₂, l₃]) =
      (1 - cnfExtSubst l₁) * ((1 - cnfExtSubst l₂) * (1 - cnfExtSubst l₃)) := by
  simp [cnfClausePoly_eq_prod]

private theorem td_cnfExtSubst {n s : ℕ} (l : Lit (CnfCircuitVar n s)) :
    (cnfExtSubst l).totalDegree ≤ 1 := by
  rcases l with ⟨_ | ⟨v, a, i⟩ | ⟨v, a, u⟩, _ | _⟩
  · exact totalDegree_var_le _
  · exact totalDegree_var_le _
  · exact td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _
  · exact td_sub (by simp) (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _)
  · exact td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _
  · exact td_sub (by simp) (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _)

/-- Local Boolean completeness in constant degree: if `ax₀, cl₀ ∈ ℝ[Fin k]` (`deg(ax₀) ≤ d_a`,
`deg(cl₀) ≤ d_c`, `k + d_a ≤ D`, `d_c ≤ D`) satisfy `eval b ax₀ = 0 → eval b cl₀ = 0` for every
`b : Fin k → Bool`, and `φ : Fin k → CircuitVar n s` embeds `ax₀` into an axiom
`aeval (cvar ∘ φ) ax₀ ∈ circuitFormula s f`, then `aeval (cvar ∘ φ) cl₀` has a Nullstellensatz
derivation from `circuitFormula s f` of degree at most `D`. -/
private theorem ns_local_of_axiom {n s k d_a d_c D : ℕ} {f : BitString n → Bool}
    (φ : Fin k → CircuitVar n s) (ax₀ cl₀ : MvPolynomial (Fin k) ℝ)
    (hda : ax₀.totalDegree ≤ d_a) (hdc : cl₀.totalDegree ≤ d_c)
    (hD1 : k + d_a ≤ D) (hD2 : d_c ≤ D)
    (hmem : aeval (fun i ↦ cvar (φ i)) ax₀ ∈ circuitFormula s f)
    (himp : ∀ b : Fin k → Bool, eval (boolPoint ℝ b) ax₀ = 0 → eval (boolPoint ℝ b) cl₀ = 0) :
    NsDerivableInDegree (circuitFormula s f) (aeval (fun i ↦ cvar (φ i)) cl₀) D := by
  classical
  let ι : Fin k → MvPolynomial (Lit (CircuitVar n s)) ℝ := fun i ↦ cvar (φ i)
  have hι_deg : ∀ i : Fin k, (ι i).totalDegree ≤ 1 := fun _ ↦ td_cvar _
  let q₀ : MvPolynomial (Fin k) ℝ := ∑ b : Fin k → Bool,
    C (if eval (boolPoint ℝ b) ax₀ = 0 then 0
       else eval (boolPoint ℝ b) cl₀ / eval (boolPoint ℝ b) ax₀) *
      ∏ i : Fin k, (if b i then X i else 1 - X i)
  have hq₀_td : q₀.totalDegree ≤ k := td_sum_le_of_forall _ _ fun b _ ↦ by
    simpa only [zero_add] using td_mul (d₁ := 0) (d₂ := k) (by simp [totalDegree_C])
      ((totalDegree_finsetProd _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ by
          cases b i
          · exact td_sub (by simp) (totalDegree_var_le i)
          · exact totalDegree_var_le i).trans (by simp))
  have hq₀_ev : ∀ a : Fin k → Bool, eval (boolPoint ℝ a) (cl₀ - q₀ * ax₀) = 0 := fun a ↦ by
    simp only [map_sub, map_mul, q₀, map_sum]
    rw [Finset.sum_eq_single a]
    · have hprod : eval (boolPoint ℝ a) (∏ i : Fin k, (if a i then X i else 1 - X i)) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun i _ ↦ by cases h : a i <;> simp [h]
      simp only [eval_C, hprod, mul_one]
      split_ifs with h0
      · simp [h0, himp a h0]
      · rw [div_mul_cancel₀ _ h0, sub_self]
    · intro b _ hne
      have hex : ∃ i, b i ≠ a i := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      cases hb : b i <;> cases ha : a i <;> simp_all
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hrem_td : (cl₀ - q₀ * ax₀).totalDegree ≤ D :=
    td_sub (hdc.trans hD2) ((td_mul hq₀_td hda).trans hD1)
  obtain ⟨r, hr_eq, hr_td, -⟩ := zero_mod_bool hrem_td hq₀_ev
  have hsplit : aeval ι cl₀ = aeval ι q₀ * aeval ι ax₀ +
      ∑ i : Fin k, aeval ι (r i) * boolAxiom ℝ (Lit.pos (φ i)) := by
    have h1 := congrArg (aeval ι) hr_eq
    simp only [map_sub, map_mul, map_sum, boolAxiom_eq_sub, map_pow, aeval_X, ι, cvar_eq_X] at h1 ⊢
    linear_combination h1
  rw [hsplit]
  have htd_aeval : ∀ {d' : ℕ} (p : MvPolynomial (Fin k) ℝ),
      p.totalDegree ≤ d' → (aeval ι p).totalDegree ≤ d' := fun p hp ↦
    (totalDegree_aeval_le_mul hι_deg p).trans (by simpa using hp)
  have p1 : NsDerivableInDegree (circuitFormula s f) (aeval ι q₀ * aeval ι ax₀) D :=
    ns_mul_axiom _ hmem (by rw [← map_mul]; exact htd_aeval _ ((td_mul hq₀_td hda).trans hD1))
  have p2 : NsDerivableInDegree (circuitFormula s f)
      (∑ i : Fin k, aeval ι (r i) * boolAxiom ℝ (Lit.pos (φ i))) D :=
    NsDerivableInDegree.finsetSum Finset.univ fun i _ ↦ ns_mul_axiom _ (mem_cf_bool _) (by
      have heq : aeval ι (r i) * boolAxiom ℝ (Lit.pos (φ i)) =
          aeval ι (r i * boolAxiom ℝ i) := by simp [boolAxiom_eq_sub, map_mul, map_sub, map_pow, ι,
            cvar_eq_X]
      rw [heq]; exact htd_aeval _ (hr_td i))
  exact p1.add p2

/-- Rewrite a base clause `cl` over `base` literals modulo complementation axioms `1 - x - x̄`
so every `cbar w` becomes `1 - cvar w` (preserving Nullstellensatz derivability in degree
`≤ cl.length ≤ 4`). -/
private noncomputable def litBasePoly {n s : ℕ} (w : CircuitVar n s) (isNeg : Bool) :
    MvPolynomial (Lit (CircuitVar n s)) ℝ :=
  if isNeg then cvar w else 1 - cvar w

private theorem ns_clause_of_posPoly {n s : ℕ} {f : BitString n → Bool}
    (ls : List (CircuitVar n s × Bool)) {D : ℕ} (hlen : ls.length ≤ D)
    (hp : NsDerivableInDegree (circuitFormula s f)
      ((ls.map fun p ↦ litBasePoly p.1 p.2).prod) D) :
    NsDerivableInDegree (circuitFormula s f)
      (aeval cnfExtSubst (cnfClausePoly (ls.map fun p ↦ (.base p.1, p.2)))) D := by
  have hdiff : ∀ l : List (CircuitVar n s × Bool),
      NsDerivableInDegree (circuitFormula s f)
        (aeval cnfExtSubst (cnfClausePoly (l.map fun p ↦ (.base p.1, p.2))) -
          (l.map fun p ↦ litBasePoly p.1 p.2).prod) l.length := fun l ↦ by
    induction l with
    | nil =>
      simp only [cnfClausePoly_eq_prod, List.map_nil, List.prod_nil, map_one, sub_self,
        List.length_nil]
      exact NsDerivableInDegree.of_list [] (by simp) (by simp)
    | cons p ls ih =>
      rcases p with ⟨w, b⟩
      set A := aeval cnfExtSubst (cnfClausePoly (ls.map fun q ↦ (.base q.1, q.2)))
      set B := (ls.map fun q ↦ litBasePoly q.1 q.2).prod
      have htdA : A.totalDegree ≤ ls.length := by
        have hstep : ∀ r : List (CircuitVar n s × Bool),
            (aeval cnfExtSubst (cnfClausePoly (r.map fun q ↦ (.base q.1, q.2)))).totalDegree ≤
              r.length := fun r ↦ by
          induction r with
          | nil => simp [cnfClausePoly_eq_prod]
          | cons q rs ir =>
            simp only [cnfClausePoly_eq_prod, List.map_cons, List.prod_cons, map_mul, map_sub,
              map_one,
              aeval_X, cnfExtSubst, List.length_cons]
            rw [Nat.add_comm]
            exact td_mul (td_sub (by simp) (totalDegree_var_le _)) ir
        exact hstep ls
      have hhead : aeval cnfExtSubst (cnfClausePoly ((w, b) :: ls |>.map fun q ↦ (.base q.1, q.2)))
          = (1 - X (w, b)) * A := by
        simp [cnfClausePoly_eq_prod, map_mul, map_sub, map_one, cnfExtSubst, A]
      rw [hhead, List.map_cons, List.prod_cons, List.length_cons]
      cases b
      · have hid : (1 - X (w, false)) * A - litBasePoly w false * B =
            (1 - cvar w) * (A - B) := by dsimp [litBasePoly, cvar_eq_X, Lit.pos_eq_pair]; ring
        rw [hid, Nat.add_comm]
        exact ns_mul_left (td_sub (by simp) (td_cvar w)) ih
      · have hid : (1 - X (w, true)) * A - litBasePoly w true * B =
            A * (1 - cvar w - cbar w) + cvar w * (A - B) := by
          dsimp [litBasePoly, cvar_eq_X, cbar_eq_X, Lit.pos_eq_pair, Lit.neg_eq_pair]; ring
        rw [hid]
        have t1 := ns_mul_axiom A (mem_cf_compl (f := f) w) (d := ls.length + 1)
          (td_mul htdA (td_sub (td_sub (by simp) (td_cvar w)) (td_cbar w)))
        have t2 : NsDerivableInDegree (circuitFormula s f) (cvar w * (A - B)) (ls.length + 1) := by
          rw [Nat.add_comm]; exact ns_mul_left (td_cvar w) ih
        exact t1.add t2
  have heq : aeval cnfExtSubst (cnfClausePoly (ls.map fun p ↦ (.base p.1, p.2))) =
      (aeval cnfExtSubst (cnfClausePoly (ls.map fun p ↦ (.base p.1, p.2))) -
        (ls.map fun p ↦ litBasePoly p.1 p.2).prod) +
      (ls.map fun p ↦ litBasePoly p.1 p.2).prod := by ring
  rw [heq]; exact (ns_mono (hdiff ls) hlen).add hp

/-- Generic prefix-ladder Nullstellensatz derivation handling equations (38)–(40) for BOTH
`ax:input-cnf` and `ax:gate-cnf` (`cnf-encoding.tex:167-259`) in degree at most `3`. -/
private theorem ns_prefix_ladder {n s m : ℕ} {f : BitString n → Bool}
    (varOf : Fin m → CircuitVar n s)
    (hpair : ∀ i j : Fin m, i < j → cvar (varOf i) * cvar (varOf j) ∈ circuitFormula s f) :
    let S (i : Fin m) := ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (varOf j)
    let Sp (i : Fin m) := ∑ j ∈ Finset.univ.filter (· < i), cvar (varOf j)
    (∀ i : Fin m, NsDerivableInDegree (circuitFormula s f) (S i ^ 2 - S i) 2) ∧
    (∀ i : Fin m, NsDerivableInDegree (circuitFormula s f) (Sp i ^ 2 - Sp i) 2) ∧
    (∀ i : Fin m, NsDerivableInDegree (circuitFormula s f)
      (S i * (1 - Sp i) * (1 - cvar (varOf i))) 3) ∧
    (∀ i : Fin m, NsDerivableInDegree (circuitFormula s f) ((1 - S i) * Sp i) 2) ∧
    (∀ i : Fin m, NsDerivableInDegree (circuitFormula s f) ((1 - S i) * cvar (varOf i)) 2) := by
  classical
  intro S Sp
  have hT_sq : ∀ T : Finset (Fin m),
      NsDerivableInDegree (circuitFormula s f)
        ((∑ j ∈ T, cvar (varOf j)) ^ 2 - ∑ j ∈ T, cvar (varOf j)) 2 := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_pow (by decide : 2 ≠ 0), sub_zero]
      exact NsDerivableInDegree.of_list [] (by simp) (by simp)
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      set U := ∑ j ∈ T, cvar (varOf j)
      have hid : (cvar (varOf a) + U) ^ 2 - (cvar (varOf a) + U) =
          boolAxiom ℝ (Lit.pos (varOf a)) + (U ^ 2 - U) +
          ∑ j ∈ T, C 2 * (cvar (varOf a) * cvar (varOf j)) := by
        simp only [U, boolAxiom_eq_sub, cvar_eq_X, ← Finset.mul_sum, map_ofNat]; ring
      rw [hid]
      have p1 := ns_axiom (mem_cf_bool (f := f) (Lit.pos (varOf a))) (totalDegree_boolAxiom_le _)
      have p3 : NsDerivableInDegree (circuitFormula s f)
          (∑ j ∈ T, C 2 * (cvar (varOf a) * cvar (varOf j))) 2 :=
        NsDerivableInDegree.finsetSum T fun j hj ↦ by
          have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ns_mul_axiom (C 2) (hpair a j hlt)
              (td_mul (by simp [totalDegree_C]) (td_mul (td_cvar _) (td_cvar _)))
          · rw [mul_comm (cvar (varOf a))]
            exact ns_mul_axiom (C 2) (hpair j a hgt)
              (td_mul (by simp [totalDegree_C]) (td_mul (td_cvar _) (td_cvar _)))
      exact (p1.add ih).add p3
  have hS_split : ∀ i : Fin m, S i = Sp i + cvar (varOf i) := fun i ↦ by
    have heq : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
      ext j; simp [le_iff_eq_or_lt, eq_comm]
    have hni : i ∉ Finset.univ.filter (· < i) := by simp
    dsimp only [S, Sp]; rw [heq, Finset.sum_insert hni, add_comm]
  have hxSp : ∀ i : Fin m, NsDerivableInDegree (circuitFormula s f) (cvar (varOf i) * Sp i) 2 :=
    fun i ↦ by
      dsimp only [Sp]; rw [Finset.mul_sum]
      refine NsDerivableInDegree.finsetSum _ fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      rw [mul_comm]
      exact ns_axiom (hpair j i hji) (td_mul (td_cvar _) (td_cvar _))
  refine ⟨fun i ↦ hT_sq _, fun i ↦ hT_sq _, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · -- (38): `S_i * (1 - Sp_i) * (1 - x_i)`
    have htdSp : (Sp i).totalDegree ≤ 1 := td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _
    have hid : S i * (1 - Sp i) * (1 - cvar (varOf i)) =
        (-(1 - cvar (varOf i))) * (Sp i ^ 2 - Sp i) +
        (-(1 - Sp i)) * boolAxiom ℝ (Lit.pos (varOf i)) := by
      rw [hS_split i]; simp only [boolAxiom_eq_sub, cvar_eq_X]; ring
    rw [hid]
    have t1 : NsDerivableInDegree (circuitFormula s f)
        ((-(1 - cvar (varOf i))) * (Sp i ^ 2 - Sp i)) 3 :=
      ns_mul_left ((totalDegree_neg _).trans_le (td_sub (by simp) (td_cvar _))) (hT_sq _)
    have t2 := ns_mul_axiom (-(1 - Sp i)) (mem_cf_bool (f := f) (Lit.pos (varOf i))) (d := 3)
      (td_mul ((totalDegree_neg _).trans_le (td_sub (by simp) htdSp)) (totalDegree_boolAxiom_le _))
    exact t1.add t2
  · -- (39): `(1 - S_i) * Sp_i = -(Sp_i ^ 2 - Sp_i) - x_i * Sp_i`
    have hid : (1 - S i) * Sp i = -(Sp i ^ 2 - Sp i) - cvar (varOf i) * Sp i := by
      rw [hS_split i]; ring
    rw [hid]; exact ns_sub (hT_sq _).neg (hxSp i)
  · -- (40): `(1 - S_i) * x_i = -(x_i ^ 2 - x_i) - x_i * Sp_i`
    have hid : (1 - S i) * cvar (varOf i) =
        -boolAxiom ℝ (Lit.pos (varOf i)) - cvar (varOf i) * Sp i := by
      rw [hS_split i]; simp only [boolAxiom_eq_sub, cvar_eq_X]; ring
    rw [hid]
    exact ns_sub (ns_axiom (mem_cf_bool _) (totalDegree_boolAxiom_le _)).neg (hxSp i)

private theorem ns_prefix_eq38 {n s m : ℕ} {f : BitString n → Bool}
    (varOf : Fin m → CircuitVar n s)
    (hpair : ∀ i j : Fin m, i < j → cvar (varOf i) * cvar (varOf j) ∈ circuitFormula s f)
    (i : Fin m) :
    let S := ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (varOf j)
    let Sp := ∑ j ∈ Finset.univ.filter (· < i), cvar (varOf j)
    NsDerivableInDegree (circuitFormula s f) (S * (1 - Sp) * (1 - cvar (varOf i))) 3 :=
  (ns_prefix_ladder (f := f) varOf hpair).2.2.1 i

/-- Every substituted axiom of `Circuit_s^CNF(f)|_ρ` admits a degree-`≤ 7` Nullstellensatz
derivation from `Circuit_s(f)` (`cnf-encoding.tex:159-263`). -/
private theorem ns_cnf_axiom_derivable {n s : ℕ} (f : BitString n → Bool) :
    ∀ q ∈ circuitCnfFormula s f,
      NsDerivableInDegree (circuitFormula s f) (aeval cnfExtSubst q) 7 := by
  classical
  have htdX : ∀ {k : ℕ} (i : Fin k), (X i : MvPolynomial (Fin k) ℝ).totalDegree ≤ 1 :=
    fun i ↦ totalDegree_var_le i
  have h1sub : ∀ {k : ℕ} (i : Fin k), (1 - X i : MvPolynomial (Fin k) ℝ).totalDegree ≤ 1 :=
    fun i ↦ td_sub (by simp) (htdX i)
  -- Shorthand for 3-variable exact-one clauses (24) & (25)
  have hexact3 : ∀ (w₀ w₁ w₂ : CircuitVar n s),
      cvar w₀ + cvar w₁ + cvar w₂ - 1 ∈ circuitFormula s f →
      ∀ ls ∈ ([[(w₀, false), (w₁, false), (w₂, false)],
               [(w₀, true), (w₁, true)], [(w₁, true), (w₂, true)],
               [(w₀, true), (w₂, true)]] : List (List (CircuitVar n s × Bool))),
        NsDerivableInDegree (circuitFormula s f)
          (aeval cnfExtSubst (cnfClausePoly (ls.map fun p ↦ (.base p.1, p.2)))) 7 := by
    intro w₀ w₁ w₂ hmem ls hls
    let φ : Fin 3 → CircuitVar n s := ![w₀, w₁, w₂]
    let ax₀ : MvPolynomial (Fin 3) ℝ := X 0 + X 1 + X 2 - 1
    have hda : ax₀.totalDegree ≤ 1 := td_sub (td_add (td_add (htdX 0) (htdX 1)) (htdX 2)) (by simp)
    have hmem' : aeval (fun i ↦ cvar (φ i)) ax₀ ∈ circuitFormula s f := by
      simpa [ax₀, φ, map_sub, map_add, map_one] using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl
    · refine ns_clause_of_posPoly _ (by simp) ?_
      simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ ax₀
        ((1 - X 0) * ((1 - X 1) * (1 - X 2))) hda
        (td_mul (h1sub 0) (td_mul (h1sub 1) (h1sub 2))) (by omega) (by omega) hmem'
        (fun b hb ↦ by cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
          simp_all [ax₀])
    · refine ns_clause_of_posPoly _ (by simp) ?_
      simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ ax₀ (X 0 * X 1) hda
        (td_mul (htdX 0) (htdX 1)) (by omega) (by omega) hmem'
        (fun b hb ↦ by cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
          simp_all [ax₀])
    · refine ns_clause_of_posPoly _ (by simp) ?_
      simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ ax₀ (X 1 * X 2) hda
        (td_mul (htdX 1) (htdX 2)) (by omega) (by omega) hmem'
        (fun b hb ↦ by cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
          simp_all [ax₀])
    · refine ns_clause_of_posPoly _ (by simp) ?_
      simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ ax₀ (X 0 * X 2) hda
        (td_mul (htdX 0) (htdX 2)) (by omega) (by omega) hmem'
        (fun b hb ↦ by cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
          simp_all [ax₀])
  intro q hq
  simp only [circuitCnfFormula_eq_append, List.mem_append] at hq
  rcases hq with hcl_mem | hbool
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hcl_mem
    simp only [circuitCnfClauses_eq_append, List.mem_append] at hcl
    rcases hcl with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
      h) | h) | h) | h) | h
    · -- (24) wire kind
      obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp h1
      have hax : cvar (.isFromConst v a) + cvar (.isFromInput v a) + cvar (.isFromGate v a) - 1 ∈
          circuitFormula s f := mem_cf_struct <| by
        simp only [circuitStructAxioms_eq_append,
          List.mem_append]; left; left; left; left; left; left; left
        exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          List.mem_map_of_mem (by cases a <;> simp)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hexact3 _ _ _ hax [(_, false), (_, false), (_, false)] (by simp)
      · exact hexact3 _ _ _ hax [(_, true), (_, true)] (by simp)
      · exact hexact3 _ _ _ hax [(_, true), (_, true)] (by simp)
      · exact hexact3 _ _ _ hax [(_, true), (_, true)] (by simp)
    · -- `v = 0` boundary `[negB (isFromGate v a)]`
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
      split_ifs at hm with hv0; swap; · exact (List.not_mem_nil hm).elim
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      refine ns_clause_of_posPoly [(.isFromGate v a, true)] (by simp) ?_
      have hax : cvar (.isFromGate v a) ∈ circuitFormula s f := mem_cf_struct <| by
        simp only [circuitStructAxioms_eq_append,
          List.mem_append]; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          by simp only [hv0, ↓reduceIte]; exact List.mem_map_of_mem (by cases a <;> simp)⟩
      simpa [litBasePoly] using ns_axiom hax ((td_cvar _).trans (by omega))
    · -- `n = 0` boundary `[negB (isFromInput v a)]`
      split_ifs at h with hn0; swap; · exact (List.not_mem_nil h).elim
      obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      refine ns_clause_of_posPoly [(.isFromInput v a, true)] (by simp) ?_
      have hax : cvar (.isFromInput v a) ∈ circuitFormula s f := mem_cf_struct <| by
        simp only [circuitStructAxioms_eq_append, hn0, ↓reduceIte, List.mem_append]
        left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          List.mem_map_of_mem (by cases a <;> simp)⟩
      simpa [litBasePoly] using ns_axiom hax ((td_cvar _).trans (by omega))
    · -- (25) gate op
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
      have hax : cvar (.isNeg v) + cvar (.isOr v) + cvar (.isAnd v) - 1 ∈ circuitFormula s f :=
        mem_cf_struct <| by
          simp only [circuitStructAxioms_eq_append, List.mem_append]; left; left; left; left; right
          exact List.mem_map_of_mem (List.mem_finRange v)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hexact3 _ _ _ hax [(_, false), (_, false), (_, false)] (by simp)
      · exact hexact3 _ _ _ hax [(_, true), (_, true)] (by simp)
      · exact hexact3 _ _ _ hax [(_, true), (_, true)] (by simp)
      · exact hexact3 _ _ _ hax [(_, true), (_, true)] (by simp)
    · -- (36) `IsInput^≤(v, a, n - 1)`
      split_ifs at h with hn; swap; · exact (List.not_mem_nil h).elim
      obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      have hax : (∑ j : Fin n, cvar (.isInput v a j)) - 1 ∈ circuitFormula s f :=
        mem_cf_struct <| by
          simp only [circuitStructAxioms_eq_append, hn, ↓reduceIte,
            List.mem_append]; left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            List.mem_map_of_mem (by cases a <;> simp)⟩
      have hflt : ∀ inst : DecidablePred (· ≤ (⟨n - 1, by omega⟩ : Fin n)),
          @Finset.filter (Fin n) _ inst Finset.univ = Finset.univ := fun _ ↦ by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)
      have heq : aeval cnfExtSubst (cnfClausePoly [Lit.pos (.isInputLE v a ⟨n - 1, by omega⟩)]) =
          -((∑ j : Fin n, cvar (.isInput v a j)) - 1) := by
        rw [aeval_cl₁]; dsimp only [cnfExtSubst, Lit.pos_eq_pair]; rw [hflt]; ring
      rw [heq]
      exact (ns_axiom hax ((td_sub (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _)
        td_one).trans (by omega))).neg
    · -- (37) `¬(IsInput i ∧ IsInput j)` (`i < j`)
      obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h2
      obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp h3
      split_ifs at hm with hij; swap; · exact (List.not_mem_nil hm).elim
      obtain rfl := List.mem_singleton.mp hm
      refine ns_clause_of_posPoly [(.isInput v a i, true), (.isInput v a j, true)] (by simp) ?_
      simpa [litBasePoly, mul_one] using ns_axiom (mem_cf_isInput_mul v a hij)
        ((td_mul (td_cvar _) (td_cvar _)).trans (by omega))
    · -- (38)–(40) `IsInput^≤` ladder
      obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h2
      have hlad := ns_prefix_ladder (f := f) (fun j : Fin n ↦ .isInput v a j)
        (fun j₁ j₂ h12 ↦ mem_cf_isInput_mul v a h12)
      split_ifs at hm with hi
      · have hflt : ∀ inst : DecidablePred (· ≤ (⟨i.val - 1, by omega⟩ : Fin n)),
            @Finset.filter (Fin n) _ inst Finset.univ = Finset.univ.filter (· < i) := fun _ ↦ by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← Fin.val_fin_le, ← Fin.val_fin_lt]; omega
        have hflt_le : ∀ inst : DecidablePred (· ≤ i),
            @Finset.filter (Fin n) _ inst Finset.univ = Finset.univ.filter (· ≤ i) := fun _ ↦ by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · have heq : aeval cnfExtSubst (cnfClausePoly [Lit.neg (.isInputLE v a i),
              Lit.pos (.isInputLE v a ⟨i.val - 1, by omega⟩), posB (.isInput v a i)]) =
              (∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)) *
              (1 - ∑ j ∈ Finset.univ.filter (· < i), cvar (.isInput v a j)) *
              (1 - cvar (.isInput v a i)) := by
            rw [aeval_cl₃]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, Lit.neg_eq_pair, posB_eq_pos,
              cvar_eq_X]
            rw [hflt, hflt_le]; ring
          rw [heq]; exact ns_mono (ns_prefix_eq38 (fun j ↦ .isInput v a j)
            (fun _ _ ↦ mem_cf_isInput_mul v a) i) (by omega)
        · have heq : aeval cnfExtSubst (cnfClausePoly [Lit.pos (.isInputLE v a i),
              Lit.neg (.isInputLE v a ⟨i.val - 1, by omega⟩)]) =
              (1 - ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)) *
              (∑ j ∈ Finset.univ.filter (· < i), cvar (.isInput v a j)) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, Lit.neg_eq_pair]; rw [hflt,
              hflt_le]; ring
          rw [heq]; exact ns_mono (hlad.2.2.2.1 i) (by omega)
        · have hsub : aeval cnfExtSubst (cnfClausePoly [Lit.pos (.isInputLE v a i),
              negB (.isInput v a i)]) =
              (1 - ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)) *
                (1 - cvar (.isInput v a i) - cbar (.isInput v a i)) +
              (1 - ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)) *
                cvar (.isInput v a i) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, negB_eq_neg, cvar_eq_X,
              cbar_eq_X, Lit.neg_eq_pair]
            rw [hflt_le]; ring
          rw [hsub]
          exact (ns_mul_axiom _ (mem_cf_compl (f := f) (.isInput v a i)) (d := 7)
            ((td_mul (td_sub td_one (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _))
              (td_sub (td_sub td_one (td_cvar _)) (td_cbar _))).trans (by decide))).add
            (ns_mono (hlad.2.2.2.2 i) (by omega))
      · have hi0 : ∀ inst : DecidablePred (· ≤ i),
            @Finset.filter (Fin n) _ inst Finset.univ = {i} := fun _ ↦ by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            ← Fin.val_fin_le, Fin.ext_iff]; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · have heq : aeval cnfExtSubst
              (cnfClausePoly [Lit.neg (.isInputLE v a i), posB (.isInput v a i)]) =
              -boolAxiom ℝ (Lit.pos (.isInput v a i)) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.neg_eq_pair, posB_eq_pos, Lit.pos_eq_pair,
              boolAxiom_eq_sub, cvar_eq_X]
            rw [hi0, Finset.sum_singleton]; ring
          rw [heq]
          exact (ns_axiom (mem_cf_bool _) ((totalDegree_boolAxiom_le _).trans (by omega))).neg
        · have heq : aeval cnfExtSubst
              (cnfClausePoly [Lit.pos (.isInputLE v a i), negB (.isInput v a i)]) =
              (1 - cvar (.isInput v a i)) * (1 - cvar (.isInput v a i) - cbar (.isInput v a i)) -
              boolAxiom ℝ (Lit.pos (.isInput v a i)) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, negB_eq_neg, Lit.neg_eq_pair,
              boolAxiom_eq_sub, cvar_eq_X, cbar_eq_X]
            rw [hi0, Finset.sum_singleton]; ring
          rw [heq]
          exact ns_sub (ns_mul_axiom _ (mem_cf_compl _)
            ((td_mul (td_sub td_one (td_cvar _))
              (td_sub (td_sub td_one (td_cvar _)) (td_cbar _))).trans (by omega)))
            (ns_axiom (mem_cf_bool _) ((totalDegree_boolAxiom_le _).trans (by omega)))
    · -- (27a) `IsGate^≤(v, a, v - 1)`
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
      split_ifs at hm with hv; swap; · exact (List.not_mem_nil hm).elim
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      have hax : (∑ u : Fin v.val, cvar (.isGate v a u)) - 1 ∈ circuitFormula s f :=
        mem_cf_struct <| by
          simp only [circuitStructAxioms_eq_append, List.mem_append]; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            by simp only [hv, ↓reduceIte]; exact List.mem_map_of_mem (by cases a <;> simp)⟩
      have hflt : ∀ inst : DecidablePred (· ≤ (⟨v.val - 1, by omega⟩ : Fin v.val)),
          @Finset.filter (Fin v.val) _ inst Finset.univ = Finset.univ := fun _ ↦ by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Fin.le_def.mpr (Nat.le_sub_one_of_lt u.isLt)
      have heq : aeval (cnfExtSubst (n := n))
          (cnfClausePoly [Lit.pos (.isGateLE v a ⟨v.val - 1, by omega⟩)])
          = -((∑ u : Fin v.val, cvar (n := n) (.isGate v a u)) - 1) := by
        rw [aeval_cl₁]; dsimp only [cnfExtSubst, Lit.pos_eq_pair]; rw [hflt]; ring
      rw [heq]
      exact (ns_axiom hax ((td_sub (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _)
        (by simp)).trans (by omega))).neg
    · -- (27b) `¬(IsGate u ∧ IsGate u')` (`u < u'`)
      obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨u, _, h3⟩ := List.mem_flatMap.mp h2
      obtain ⟨u', _, hm⟩ := List.mem_flatMap.mp h3
      split_ifs at hm with hu; swap; · exact (List.not_mem_nil hm).elim
      obtain rfl := List.mem_singleton.mp hm
      refine ns_clause_of_posPoly [(.isGate v a u, true), (.isGate v a u', true)] (by simp) ?_
      simpa [litBasePoly, mul_one] using ns_axiom (mem_cf_isGate_mul v a hu)
        ((td_mul (td_cvar _) (td_cvar _)).trans (by omega))
    · -- (27c) `IsGate^≤` ladder
      obtain ⟨v, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨u, _, hm⟩ := List.mem_flatMap.mp h2
      have hlad := ns_prefix_ladder (f := f) (fun w : Fin v.val ↦ .isGate v a w)
        (fun w₁ w₂ h12 ↦ mem_cf_isGate_mul v a h12)
      split_ifs at hm with hu
      · have hflt : ∀ inst : DecidablePred (· ≤ (⟨u.val - 1, by omega⟩ : Fin v.val)),
            @Finset.filter (Fin v.val) _ inst Finset.univ = Finset.univ.filter (· < u) := fun _ ↦ by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← Fin.val_fin_le, ← Fin.val_fin_lt]; omega
        have hflt_le : ∀ inst : DecidablePred (· ≤ u),
            @Finset.filter (Fin v.val) _ inst Finset.univ = Finset.univ.filter (· ≤ u) := fun _ ↦ by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · have heq : aeval (cnfExtSubst (n := n)) (cnfClausePoly [Lit.neg (.isGateLE v a u),
              Lit.pos (.isGateLE v a ⟨u.val - 1, by omega⟩), posB (.isGate v a u)]) =
              (∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w)) *
              (1 - ∑ w ∈ Finset.univ.filter (· < u), cvar (n := n) (.isGate v a w)) *
              (1 - cvar (n := n) (.isGate v a u)) := by
            rw [aeval_cl₃]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, Lit.neg_eq_pair, posB_eq_pos,
              cvar_eq_X]
            rw [hflt, hflt_le]; ring
          rw [heq]; exact ns_mono (ns_prefix_eq38 (fun w ↦ .isGate v a w)
            (fun _ _ ↦ mem_cf_isGate_mul v a) u) (by omega)
        · have heq : aeval (cnfExtSubst (n := n)) (cnfClausePoly [Lit.pos (.isGateLE v a u),
              Lit.neg (.isGateLE v a ⟨u.val - 1, by omega⟩)]) =
              (1 - ∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w)) *
              (∑ w ∈ Finset.univ.filter (· < u), cvar (n := n) (.isGate v a w)) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, Lit.neg_eq_pair]; rw [hflt,
              hflt_le]; ring
          rw [heq]; exact ns_mono (hlad.2.2.2.1 u) (by omega)
        · have hsub : aeval (cnfExtSubst (n := n)) (cnfClausePoly [Lit.pos (.isGateLE v a u),
              negB (.isGate v a u)]) =
              (1 - ∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w)) *
                (1 - cvar (n := n) (.isGate v a u) - cbar (n := n) (.isGate v a u)) +
              (1 - ∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w)) *
                cvar (n := n) (.isGate v a u) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, negB_eq_neg, Lit.neg_eq_pair,
              cvar_eq_X, cbar_eq_X]
            rw [hflt_le]; ring
          rw [hsub]
          exact (ns_mul_axiom _ (mem_cf_compl (f := f) (.isGate v a u)) (d := 7)
            ((td_mul (td_sub td_one (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _))
              (td_sub (td_sub td_one (td_cvar _)) (td_cbar _))).trans (by decide))).add
            (ns_mono (hlad.2.2.2.2 u) (by omega))
      · have hu0 : ∀ inst : DecidablePred (· ≤ u),
            @Finset.filter (Fin v.val) _ inst Finset.univ = {u} := fun _ ↦ by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            ← Fin.val_fin_le, Fin.ext_iff]; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · have heq : aeval (cnfExtSubst (n := n))
              (cnfClausePoly [Lit.neg (.isGateLE v a u), posB (.isGate v a u)]) =
              -boolAxiom ℝ (Lit.pos (CircuitVar.isGate (n := n) v a u)) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.neg_eq_pair, posB_eq_pos, Lit.pos_eq_pair,
              boolAxiom_eq_sub, cvar_eq_X]
            rw [hu0, Finset.sum_singleton]; ring
          rw [heq]
          exact (ns_axiom (mem_cf_bool _) ((totalDegree_boolAxiom_le _).trans (by omega))).neg
        · have heq : aeval (cnfExtSubst (n := n))
              (cnfClausePoly [Lit.pos (.isGateLE v a u), negB (.isGate v a u)]) =
              (1 - cvar (n := n) (.isGate v a u)) *
                (1 - cvar (n := n) (.isGate v a u) - cbar (n := n) (.isGate v a u)) -
              boolAxiom ℝ (Lit.pos (CircuitVar.isGate (n := n) v a u)) := by
            rw [aeval_cl₂]; dsimp only [cnfExtSubst, Lit.pos_eq_pair, negB_eq_neg, Lit.neg_eq_pair,
              boolAxiom_eq_sub, cvar_eq_X, cbar_eq_X]
            rw [hu0, Finset.sum_singleton]; ring
          rw [heq]
          exact ns_sub (ns_mul_axiom (1 - cvar (n := n) (.isGate v a u)) (mem_cf_compl _) (d := 7)
            ((td_mul (td_sub td_one (td_cvar _))
              (td_sub (td_sub td_one (td_cvar _)) (td_cbar _))).trans (by decide)))
            (ns_axiom (mem_cf_bool _) ((totalDegree_boolAxiom_le _).trans (by omega)))
    · -- (28) `IsFromConst(v, a) → (In ≡ ConstVal)`
      obtain ⟨α, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp h2
      let φ : Fin 3 → CircuitVar n s := ![.isFromConst v a, .inWire α v a, .constVal v a]
      have hax₀ : cvar (.isFromConst v a) * (cvar (.inWire α v a) - cvar (.constVal v a)) ∈
          circuitFormula s f := mem_cf_eval <| by
        simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; left; left; left
        exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
          List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            List.mem_map_of_mem (by cases a <;> simp)⟩⟩
      have hax : aeval (fun i ↦ cvar (φ i)) (X 0 * (X 1 - X 2) : MvPolynomial (Fin 3) ℝ) ∈
          circuitFormula s f := by simpa [φ] using hax₀
      have hda : (X 0 * (X 1 - X 2) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
        td_mul (htdX 0) (td_sub (htdX 1) (htdX 2))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · refine ns_clause_of_posPoly [(φ 0, true), (φ 1, true), (φ 2, false)] (by simp) ?_
        simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ _
          (X 0 * (X 1 * (1 - X 2))) hda (td_mul (htdX 0) (td_mul (htdX 1) (h1sub 2)))
          (by omega) (by omega) hax (fun b hb ↦ by
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
              simp [h0, h1, h2] at hb ⊢)
      · refine ns_clause_of_posPoly [(φ 0, true), (φ 1, false), (φ 2, true)] (by simp) ?_
        simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ _
          (X 0 * ((1 - X 1) * X 2)) hda (td_mul (htdX 0) (td_mul (h1sub 1) (htdX 2)))
          (by omega) (by omega) hax (fun b hb ↦ by
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
              simp [h0, h1, h2] at hb ⊢)
    · -- (29) `IsFromInput ∧ IsInput → In ≡ α_i`
      obtain ⟨α, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨a, _, h3⟩ := List.mem_flatMap.mp h2
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h3
      have hax : cvar (.isFromInput v a) * cvar (.isInput v a i) *
          (cvar (.inWire α v a) - boolConst (α i)) ∈ circuitFormula s f := mem_cf_eval <| by
        simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
          List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
            ⟨a, by cases a <;> simp, List.mem_map_of_mem (List.mem_finRange i)⟩⟩⟩
      cases hα : α i
      · refine ns_clause_of_posPoly
          [(.isFromInput v a, true), (.isInput v a i, true), (.inWire α v a, true)] (by simp) ?_
        rw [hα] at hax
        simpa [litBasePoly, boolConst_eq_ite, mul_one, mul_assoc] using
          ns_axiom hax ((td_mul (td_mul (td_cvar _) (td_cvar _))
            (td_sub (td_cvar _) (by simp [boolConst_eq_ite]))).trans (by omega))
      · refine ns_clause_of_posPoly
          [(.isFromInput v a, true), (.isInput v a i, true), (.inWire α v a, false)] (by simp) ?_
        rw [hα] at hax
        have heq : cvar (.isFromInput v a) * (cvar (.isInput v a i) *
            ((1 - cvar (.inWire α v a)) * 1)) =
            -(cvar (.isFromInput v a) * cvar (.isInput v a i) *
              (cvar (.inWire α v a) - boolConst true)) := by simp [boolConst_eq_ite]; ring
        change NsDerivableInDegree _ (cvar (.isFromInput v a) *
          (cvar (.isInput v a i) * ((1 - cvar (.inWire α v a)) * 1))) 7
        rw [heq]
        exact (ns_axiom hax (d := 7) ((td_mul (td_mul (td_cvar _) (td_cvar _))
          (td_sub (td_cvar _) td_one)).trans (by decide))).neg
    · -- (30) `IsFromGate ∧ IsGate → In ≡ Out_u` (4 vars, ax deg 3 → `4 + 3 = 7`)
      obtain ⟨α, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨a, _, h3⟩ := List.mem_flatMap.mp h2
      obtain ⟨u, _, hm⟩ := List.mem_flatMap.mp h3
      set u' : Fin s := ⟨u.val, u.isLt.trans v.isLt⟩
      let φ : Fin 4 → CircuitVar n s := ![.isFromGate v a, .isGate v a u, .inWire α v a,
        .outWire α u']
      have hax₀ : cvar (.isFromGate v a) * cvar (.isGate v a u) *
          (cvar (.inWire α v a) - cvar (.outWire α u')) ∈ circuitFormula s f := mem_cf_eval <| by
        simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; left; right
        exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
          List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
            ⟨a, by cases a <;> simp, List.mem_map_of_mem (List.mem_finRange u)⟩⟩⟩
      have hax : aeval (fun i ↦ cvar (φ i)) (X 0 * X 1 * (X 2 - X 3) : MvPolynomial (Fin 4) ℝ) ∈
          circuitFormula s f := by simpa [φ] using hax₀
      have hda : (X 0 * X 1 * (X 2 - X 3) : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 3 :=
        td_mul (td_mul (htdX 0) (htdX 1)) (td_sub (htdX 2) (htdX 3))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · refine ns_clause_of_posPoly [(φ 0, true), (φ 1, true), (φ 2, true), (φ 3, false)]
          (by simp) ?_
        simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ _
          (X 0 * (X 1 * (X 2 * (1 - X 3)))) hda
          (td_mul (htdX 0) (td_mul (htdX 1) (td_mul (htdX 2) (h1sub 3)))) (by omega) (by omega)
          hax (fun b hb ↦ by
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
              simp [h0, h1, h2, h3] at hb ⊢)
      · refine ns_clause_of_posPoly [(φ 0, true), (φ 1, true), (φ 2, false), (φ 3, true)]
          (by simp) ?_
        simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ _
          (X 0 * (X 1 * ((1 - X 2) * X 3))) hda
          (td_mul (htdX 0) (td_mul (htdX 1) (td_mul (h1sub 2) (htdX 3)))) (by omega) (by omega)
          hax (fun b hb ↦ by
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
              simp [h0, h1, h2, h3] at hb ⊢)
    · -- (31) `IsNeg(v) → Out ≡ ¬In_1` (direct algebraic derivation in degree ≤ 3!)
      obtain ⟨α, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h1
      have hax : cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false)) ∈
          circuitFormula s f := mem_cf_eval <| by
        simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; right
        exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
          List.mem_map_of_mem (List.mem_finRange v)⟩
      have hpos_ax : NsDerivableInDegree (circuitFormula s f)
          (cvar (.isNeg v) * (cvar (.outWire α v) - (1 - cvar (.inWire α v false)))) 2 := by
        have hid : cvar (.isNeg v) * (cvar (.outWire α v) - (1 - cvar (.inWire α v false))) =
            cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false)) -
            cvar (.isNeg v) * (1 - cvar (.inWire α v false) - cbar (.inWire α v false)) := by ring
        rw [hid]
        exact ns_sub (ns_axiom hax (td_mul (td_cvar _) (td_sub (td_cvar _) (td_cbar _))))
          (ns_mul_axiom _ (mem_cf_compl _)
            (td_mul (td_cvar _) (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _))))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · refine ns_clause_of_posPoly
          [(.isNeg v, true), (.outWire α v, true), (.inWire α v false, true)] (by simp) ?_
        have hid : cvar (.isNeg v) * (cvar (.outWire α v) * (cvar (.inWire α v false) * 1)) =
            cvar (.inWire α v false) *
              (cvar (.isNeg v) * (cvar (.outWire α v) - (1 - cvar (.inWire α v false)))) -
            cvar (.isNeg v) * boolAxiom ℝ (Lit.pos (.inWire α v false)) := by
          simp [boolAxiom_eq_sub, cvar_eq_X]; ring
        change NsDerivableInDegree _ (cvar (.isNeg v) *
          (cvar (.outWire α v) * (cvar (.inWire α v false) * 1))) 7
        rw [hid]
        exact ns_mono (ns_sub (ns_mul_left (td_cvar _) hpos_ax)
          (ns_mul_axiom _ (mem_cf_bool _) (td_mul (td_cvar _) (totalDegree_boolAxiom_le _))))
          (by omega)
      · refine ns_clause_of_posPoly
          [(.isNeg v, true), (.outWire α v, false), (.inWire α v false, false)] (by simp) ?_
        have hid : cvar (.isNeg v) * ((1 - cvar (.outWire α v)) *
            ((1 - cvar (.inWire α v false)) * 1)) =
            (-(1 - cvar (.inWire α v false))) *
              (cvar (.isNeg v) * (cvar (.outWire α v) - (1 - cvar (.inWire α v false)))) -
            cvar (.isNeg v) * boolAxiom ℝ (Lit.pos (.inWire α v false)) := by
          simp [boolAxiom_eq_sub, cvar_eq_X]; ring
        change NsDerivableInDegree _ (cvar (.isNeg v) *
          ((1 - cvar (.outWire α v)) * ((1 - cvar (.inWire α v false)) * 1))) 7
        rw [hid]
        exact ns_mono (ns_sub
          (ns_mul_left ((totalDegree_neg _).trans_le (td_sub (by simp) (td_cvar _))) hpos_ax)
          (ns_mul_axiom _ (mem_cf_bool _) (td_mul (td_cvar _) (totalDegree_boolAxiom_le _))))
          (by omega)
    · -- (32) `IsOr(v) → Out ≡ In_1 ∨ In_2` (direct algebraic derivation in degree ≤ 4!)
      obtain ⟨α, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h1
      set w1 := CircuitVar.inWire α v false
      set w2 := CircuitVar.inWire α v true
      set wo := CircuitVar.outWire α v
      have hax : cvar (.isOr v) * (cvar wo - (1 - cbar w1 * cbar w2)) ∈ circuitFormula s f :=
        mem_cf_eval <| by
          simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_map_of_mem (List.mem_finRange v)⟩
      have hax_ns : NsDerivableInDegree (circuitFormula s f)
          (cvar (.isOr v) * (cvar wo - (1 - (1 - cvar w1) * (1 - cvar w2)))) 3 := by
        have hid : cvar (.isOr v) * (cvar wo - (1 - (1 - cvar w1) * (1 - cvar w2))) =
            cvar (.isOr v) * (cvar wo - (1 - cbar w1 * cbar w2)) +
            (cvar (.isOr v) * cbar w1) * (1 - cvar w2 - cbar w2) +
            (cvar (.isOr v) * (1 - cvar w2)) * (1 - cvar w1 - cbar w1) := by ring
        rw [hid]
        have t1 := ns_axiom hax (td_mul (td_cvar _)
          (td_sub ((td_cvar _).trans (by decide))
            (td_sub (by simp) (td_mul (td_cbar _) (td_cbar _)))))
        have t2 := ns_mul_axiom (cvar (.isOr v) * cbar w1) (mem_cf_compl (f := f) w2)
          (td_mul (td_mul (td_cvar _) (td_cbar _))
            (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _)))
        have t3 := ns_mul_axiom (cvar (.isOr v) * (1 - cvar w2)) (mem_cf_compl (f := f) w1)
          (td_mul (td_mul (td_cvar _) (td_sub (by simp) (td_cvar _)))
            (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _)))
        exact (t1.add t2).add t3
      set P := cvar (.isOr v) * (cvar wo - (1 - (1 - cvar w1) * (1 - cvar w2)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · refine ns_clause_of_posPoly [(.isOr v, true), (wo, true), (w1, false), (w2, false)]
          (by simp) ?_
        have hid : cvar (.isOr v) * (cvar wo * ((1 - cvar w1) * ((1 - cvar w2) * 1))) =
            ((1 - cvar w1) * (1 - cvar w2)) * P -
            (cvar (.isOr v) * (1 - cvar w2)) * boolAxiom ℝ (Lit.pos w1) -
            (cvar (.isOr v) * (1 - cvar w1) ^ 2) * boolAxiom ℝ (Lit.pos w2) := by
          dsimp [P, boolAxiom_eq_sub, cvar_eq_X]; ring
        change NsDerivableInDegree _
          (cvar (.isOr v) * (cvar wo * ((1 - cvar w1) * ((1 - cvar w2) * 1)))) 7
        rw [hid]
        have hsq1 : ((1 - cvar w1) ^ 2).totalDegree ≤ 2 := by
          rw [sq]; exact td_mul (td_sub td_one (td_cvar _)) (td_sub td_one (td_cvar _))
        have t1 := ns_mul_left (td_mul (td_sub td_one (td_cvar w1))
          (td_sub td_one (td_cvar w2))) hax_ns
        have t2 := ns_mul_axiom (cvar (.isOr v) * (1 - cvar w2))
          (mem_cf_bool (f := f) (Lit.pos w1)) (d := 5)
          ((td_mul (td_mul (td_cvar _) (td_sub td_one (td_cvar _)))
            (totalDegree_boolAxiom_le _)).trans (by omega))
        have t3 := ns_mul_axiom (cvar (.isOr v) * (1 - cvar w1) ^ 2)
          (mem_cf_bool (f := f) (Lit.pos w2))
          (d := 5) ((td_mul (td_mul (td_cvar _) hsq1) (totalDegree_boolAxiom_le _)).trans
            (by omega))
        exact ns_mono (ns_sub (ns_sub t1 t2) t3) (by omega)
      · refine ns_clause_of_posPoly [(.isOr v, true), (wo, false), (w1, true)] (by simp) ?_
        have hid : cvar (.isOr v) * ((1 - cvar wo) * (cvar w1 * 1)) =
            (-cvar w1) * P - (cvar (.isOr v) * (1 - cvar w2)) * boolAxiom ℝ (Lit.pos w1) := by
          dsimp [P, boolAxiom_eq_sub, cvar_eq_X]; ring
        change NsDerivableInDegree _ (cvar (.isOr v) * ((1 - cvar wo) * (cvar w1 * 1))) 7
        rw [hid]
        exact ns_mono (ns_sub (ns_mul_left ((totalDegree_neg _).trans_le (td_cvar w1)) hax_ns)
          (ns_mul_axiom _ (mem_cf_bool _) (d := 4) (td_mul (td_mul (td_cvar _)
            (td_sub td_one (td_cvar _))) (totalDegree_boolAxiom_le _)))) (by omega)
      · refine ns_clause_of_posPoly [(.isOr v, true), (wo, false), (w2, true)] (by simp) ?_
        have hid : cvar (.isOr v) * ((1 - cvar wo) * (cvar w2 * 1)) =
            (-cvar w2) * P - (cvar (.isOr v) * (1 - cvar w1)) * boolAxiom ℝ (Lit.pos w2) := by
          dsimp [P, boolAxiom_eq_sub, cvar_eq_X]; ring
        change NsDerivableInDegree _ (cvar (.isOr v) * ((1 - cvar wo) * (cvar w2 * 1))) 7
        rw [hid]
        exact ns_mono (ns_sub (ns_mul_left ((totalDegree_neg _).trans_le (td_cvar w2)) hax_ns)
          (ns_mul_axiom _ (mem_cf_bool _) (d := 4) (td_mul (td_mul (td_cvar _)
            (td_sub td_one (td_cvar _))) (totalDegree_boolAxiom_le _)))) (by omega)
    · -- (33) `IsAnd(v) → Out ≡ In_1 ∧ In_2` (4 vars, ax deg 3 → `4 + 3 = 7`)
      obtain ⟨α, _, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h1
      let φ : Fin 4 → CircuitVar n s :=
        ![.isAnd v, .outWire α v, .inWire α v false, .inWire α v true]
      have hax₀ : cvar (.isAnd v) *
          (cvar (.outWire α v) - cvar (.inWire α v false) * cvar (.inWire α v true)) ∈
          circuitFormula s f := mem_cf_eval <| by
        simp only [circuitEvalAxioms_eq_append, List.mem_append]; right
        exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
          List.mem_map_of_mem (List.mem_finRange v)⟩
      have hax : aeval (fun i ↦ cvar (φ i)) (X 0 * (X 1 - X 2 * X 3) : MvPolynomial (Fin 4) ℝ) ∈
          circuitFormula s f := by simpa [φ] using hax₀
      have hda : (X 0 * (X 1 - X 2 * X 3) : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 3 :=
        td_mul (htdX 0) (td_sub ((htdX 1).trans (by decide)) (td_mul (htdX 2) (htdX 3)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · refine ns_clause_of_posPoly [(φ 0, true), (φ 1, false), (φ 2, true), (φ 3, true)]
          (by simp) ?_
        simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ _
          (X 0 * ((1 - X 1) * (X 2 * X 3))) hda
          (td_mul (htdX 0) (td_mul (h1sub 1) (td_mul (htdX 2) (htdX 3)))) (by omega) (by omega)
          hax (fun b hb ↦ by
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
              simp [h0, h1, h2, h3] at hb ⊢)
      · refine ns_clause_of_posPoly [(φ 0, true), (φ 1, true), (φ 2, false)] (by simp) ?_
        simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ _
          (X 0 * (X 1 * (1 - X 2))) hda (td_mul (htdX 0) (td_mul (htdX 1) (h1sub 2)))
          (by omega) (by omega) hax (fun b hb ↦ by
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
              simp [h0, h1, h2, h3] at hb ⊢)
      · refine ns_clause_of_posPoly [(φ 0, true), (φ 1, true), (φ 3, false)] (by simp) ?_
        simpa [litBasePoly, φ, mul_one] using ns_local_of_axiom φ _
          (X 0 * (X 1 * (1 - X 3))) hda (td_mul (htdX 0) (td_mul (htdX 1) (h1sub 3)))
          (by omega) (by omega) hax (fun b hb ↦ by
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
              simp [h0, h1, h2, h3] at hb ⊢)
    · -- (34) Output clause `[posB/negB out]` (or `[]` when `s = 0`)
      split_ifs at h with hs
      · obtain ⟨α, _, rfl⟩ := List.mem_map.mp h
        set out := CircuitVar.outWire α ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
        have hax : cvar out - boolConst (f α) ∈ circuitFormula s f := by
          simp only [circuitFormula_eq_append, List.mem_append]; left; right
          simp only [circuitOutputAxioms_eq_dite, hs, ↓reduceDIte]
          exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ α))
        cases hf : f α
        · rw [hf] at hax
          have hax' : cvar out ∈ circuitFormula s f := by simpa [boolConst_eq_ite] using hax
          refine ns_clause_of_posPoly [(out, true)] (show 1 ≤ 7 by decide) ?_
          change NsDerivableInDegree _ (cvar out * 1) 7; rw [mul_one]
          exact ns_axiom hax' (d := 7) ((td_cvar _).trans (by decide))
        · rw [hf] at hax
          refine ns_clause_of_posPoly [(out, false)] (show 1 ≤ 7 by decide) ?_
          change NsDerivableInDegree _ ((1 - cvar out) * 1) 7
          rw [show (1 - cvar out) * 1 = -(cvar out - boolConst true) by simp [boolConst_true]]
          exact (ns_axiom hax (d := 7) ((td_sub (td_cvar _) td_one).trans (by decide))).neg
      · obtain rfl := List.mem_singleton.mp h
        obtain rfl : s = 0 := by omega
        have h1 : (1 : MvPolynomial (Lit (CircuitVar n 0)) ℝ) ∈ circuitFormula 0 f := by
          simp [circuitFormula_eq_append, circuitOutputAxioms_eq_dite]
        simpa [cnfClausePoly_eq_prod] using ns_axiom h1 (by simp)
  · -- Twin Boolean and complementation axioms over `CnfCircuitVar n s`
    obtain ⟨cv, _, hm⟩ := List.mem_flatMap.mp hbool
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases cv with
    | base w =>
      rcases hm with rfl | rfl | rfl
      · have heq : aeval cnfExtSubst (boolAxiom ℝ (Lit.pos (.base w))) =
            boolAxiom ℝ (Lit.pos w) := by simp [boolAxiom_eq_sub, Lit.pos_eq_pair, cnfExtSubst]
        rw [heq]; exact ns_axiom (mem_cf_bool _) ((totalDegree_boolAxiom_le _).trans (by omega))
      · have heq : aeval cnfExtSubst (boolAxiom ℝ (Lit.neg (.base w))) =
            boolAxiom ℝ (Lit.neg w) := by simp [boolAxiom_eq_sub, Lit.neg_eq_pair, cnfExtSubst]
        rw [heq]; exact ns_axiom (mem_cf_bool _) ((totalDegree_boolAxiom_le _).trans (by omega))
      · simpa [Lit.pos_eq_pair, Lit.neg_eq_pair, cnfExtSubst, cvar_eq_X,
        cbar_eq_X] using ns_axiom (mem_cf_compl w)
          ((td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _)).trans (by omega))
    | isInputLE v a i =>
      have hsq := (ns_prefix_ladder (f := f) (fun j ↦ .isInput v a j)
        (fun _ _ ↦ mem_cf_isInput_mul v a)).1 i
      rcases hm with rfl | rfl | rfl
      · have heq : aeval cnfExtSubst (boolAxiom ℝ (Lit.pos (.isInputLE v a i))) =
            (∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)) ^ 2 -
            ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j) := by
          simp only [boolAxiom_eq_sub, map_sub, map_pow, aeval_X, Lit.pos_eq_pair, cnfExtSubst]
        rw [heq]; exact ns_mono hsq (by omega)
      · have heq : aeval cnfExtSubst (boolAxiom ℝ (Lit.neg (.isInputLE v a i))) =
            (∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j)) ^ 2 -
            ∑ j ∈ Finset.univ.filter (· ≤ i), cvar (.isInput v a j) := by
          simp only [boolAxiom_eq_sub, map_sub, map_pow, aeval_X, Lit.neg_eq_pair, cnfExtSubst]
          have hf : ∀ inst : DecidablePred (· ≤ i),
              @Finset.filter (Fin n) _ inst Finset.univ = Finset.univ.filter (· ≤ i) :=
            fun _ ↦ by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hf]; ring
        rw [heq]; exact ns_mono hsq (by omega)
      · have heq : aeval cnfExtSubst
            ((1 : MvPolynomial _ ℝ) - X (Lit.pos (CnfCircuitVar.isInputLE v a i)) -
              X (Lit.neg (CnfCircuitVar.isInputLE v a i))) = 0 := by
          simp [Lit.pos_eq_pair, Lit.neg_eq_pair, cnfExtSubst]
        rw [heq]; exact NsDerivableInDegree.of_list [] (by simp) (by simp)
    | isGateLE v a u =>
      have hsq := (ns_prefix_ladder (f := f) (fun w ↦ .isGate v a w)
        (fun _ _ ↦ mem_cf_isGate_mul v a)).1 u
      rcases hm with rfl | rfl | rfl
      · have heq : aeval (cnfExtSubst (n := n)) (boolAxiom ℝ (Lit.pos (.isGateLE v a u))) =
            (∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w)) ^ 2 -
            ∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w) := by
          simp only [boolAxiom_eq_sub, map_sub, map_pow, aeval_X, Lit.pos_eq_pair, cnfExtSubst]
        rw [heq]; exact ns_mono hsq (by omega)
      · have heq : aeval (cnfExtSubst (n := n)) (boolAxiom ℝ (Lit.neg (.isGateLE v a u))) =
            (∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w)) ^ 2 -
            ∑ w ∈ Finset.univ.filter (· ≤ u), cvar (n := n) (.isGate v a w) := by
          simp only [boolAxiom_eq_sub, map_sub, map_pow, aeval_X, Lit.neg_eq_pair, cnfExtSubst]
          have hf : ∀ inst : DecidablePred (· ≤ u),
              @Finset.filter (Fin v.val) _ inst Finset.univ = Finset.univ.filter (· ≤ u) :=
            fun _ ↦ by ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hf]; ring
        rw [heq]; exact ns_mono hsq (by omega)
      · have heq : aeval (cnfExtSubst (n := n))
            ((1 : MvPolynomial _ ℝ) - X (Lit.pos (CnfCircuitVar.isGateLE v a u)) -
              X (Lit.neg (CnfCircuitVar.isGateLE v a u))) = 0 := by
          simp [Lit.pos_eq_pair, Lit.neg_eq_pair, cnfExtSubst]
        rw [heq]; exact NsDerivableInDegree.of_list [] (by simp) (by simp)

private theorem nil_not_mem_circuitCnfClauses {n s : ℕ} (hs : 0 < s) (f : BitString n → Bool) :
    [] ∉ circuitCnfClauses s f := by
  intro hcl
  simp only [circuitCnfClauses_eq_append, hs, ↓reduceDIte, List.mem_append] at hcl
  rcases hcl with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
    h) | h) | h) | h) | h
  all_goals
    repeat' (first
      | (rw [List.mem_flatMap] at h; rcases h with ⟨_, _, h⟩)
      | (rw [List.mem_map] at h; rcases h with ⟨_, _, h⟩)
      | split_ifs at h
      | (rw [List.mem_cons] at h; rcases h with h | h)
      | exact List.cons_ne_nil _ _ h
      | exact List.cons_ne_nil _ _ h.symm
      | exact List.not_mem_nil h)

private theorem cnf_subst_refutation {n s d : ℕ} {f : BitString n → Bool}
    {Fc : List (MvPolynomial (Lit (CnfCircuitVar n s)) ℝ)}
    (hax : ∀ q ∈ Fc, NsDerivableInDegree (circuitFormula s f) (aeval cnfExtSubst q) 7)
    (href : SosRefutableInDegree Fc d) :
    SosRefutableInDegree (circuitFormula s f) (d + 7) := by
  obtain ⟨π, hπ⟩ := href
  obtain ⟨hmul, hsq⟩ := SosProof.degree_le_iff.mp hπ
  have hterm : ∀ i : Fin Fc.length,
      NsDerivableInDegree (circuitFormula s f)
        (aeval cnfExtSubst (π.mult i) * aeval cnfExtSubst (Fc.get i)) (d + 7) := fun i ↦ by
    by_cases hm0 : π.mult i = 0
    · rw [hm0, map_zero, zero_mul]; exact NsDerivableInDegree.of_list [] (by simp) (by simp)
    · by_cases hf0 : Fc.get i = 0
      · rw [hf0, map_zero, mul_zero]; exact NsDerivableInDegree.of_list [] (by simp) (by simp)
      · have hmd : (π.mult i).totalDegree ≤ d :=
          (Nat.le_add_right _ _).trans ((totalDegree_mul_of_isDomain hm0 hf0) ▸ hmul i)
        have hmd' : (aeval cnfExtSubst (π.mult i)).totalDegree ≤ d :=
          (totalDegree_aeval_le_mul td_cnfExtSubst (π.mult i)).trans (by simpa using hmd)
        exact ns_mul_left hmd' (hax (Fc.get i) (List.get_mem Fc i))
  obtain ⟨mult, heq_sum, hdeg_sum⟩ :=
    NsDerivableInDegree.finsetSum (Finset.univ : Finset (Fin Fc.length)) fun i _ ↦ hterm i
  refine ⟨⟨mult, π.squares.map (aeval cnfExtSubst), ?_⟩,
    SosProof.degree_le_iff.mpr ⟨hdeg_sum, ?_⟩⟩
  · rw [heq_sum]
    have h1 := congrArg (aeval cnfExtSubst) π.eq
    simp only [map_add, map_sum, map_mul, map_list_sum, List.map_map, map_neg, map_one] at h1
    convert h1 using 2
    simp [Function.comp_def, map_pow]
  · intro sq hsq_mem
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hsq_mem
    have hsd : (aeval cnfExtSubst s₀).totalDegree ≤ s₀.totalDegree :=
      (totalDegree_aeval_le_mul td_cnfExtSubst s₀).trans (by simp)
    exact (Nat.mul_le_mul_left 2 hsd).trans ((hsq s₀ hs₀).trans (by omega))

private theorem one_le_totalDegree_of_eval_ne {σ : Type*} {p : MvPolynomial σ ℝ}
    (x y : σ → ℝ) (hne : eval x p ≠ eval y p) : 1 ≤ p.totalDegree := by
  by_contra h
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, p = C c := ⟨_, (totalDegree_eq_zero_iff_eq_C.mp (by omega))⟩
  simp at hne

private theorem eval_zero_cnfClausePoly {V : Type*} (ls : List (Lit V)) :
    eval (0 : Lit V → ℝ) (cnfClausePoly ls) = 1 := by
  induction ls with
  | nil => simp [cnfClausePoly_eq_prod]
  | cons l ls' ih =>
    change eval (0 : Lit V → ℝ) ((1 - X l) * cnfClausePoly ls') = 1
    rw [map_mul, map_sub, map_one, eval_X, Pi.zero_apply, sub_zero, one_mul, ih]

private theorem cnf_formula_pos_totalDegree {n s : ℕ} (hs : 0 < s) (f : BitString n → Bool)
    {q : MvPolynomial (Lit (CnfCircuitVar n s)) ℝ} (hq : q ∈ circuitCnfFormula s f) :
    1 ≤ q.totalDegree := by
  simp only [circuitCnfFormula_eq_append, List.mem_append] at hq
  rcases hq with hcl | hb
  · obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp hcl
    cases cl with
    | nil => exact (nil_not_mem_circuitCnfClauses hs f hcl_mem).elim
    | cons l ls =>
      refine one_le_totalDegree_of_eval_ne 0 (fun _ ↦ 1) ?_
      rw [eval_zero_cnfClausePoly]
      change (1 : ℝ) ≠ eval (fun _ ↦ 1) ((1 - X l) * cnfClausePoly ls)
      simp
  · obtain ⟨cv, _, hbm⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
    rcases hbm with rfl | rfl | rfl
    · exact one_le_totalDegree_of_eval_ne 0 (fun _ ↦ 2) (by simp [boolAxiom_eq_sub]; norm_num)
    · exact one_le_totalDegree_of_eval_ne 0 (fun _ ↦ 2) (by simp [boolAxiom_eq_sub]; norm_num)
    · exact one_le_totalDegree_of_eval_ne 0 (fun _ ↦ 1) (by simp; norm_num)

private theorem not_sosRefutableInDegree_zero_of_pos_deg {σ : Type*} {F : List (MvPolynomial σ ℝ)}
    (hpos : ∀ q ∈ F, 1 ≤ q.totalDegree) : ¬ SosRefutableInDegree F 0 := by
  rintro ⟨π, hπ⟩
  obtain ⟨hmul, _⟩ := SosProof.degree_le_iff.mp hπ
  have hterm0 : ∀ i : Fin F.length, π.mult i * F.get i = 0 := fun i ↦ by
    by_contra hne
    have h1 := hpos (F.get i) (List.get_mem F i)
    have h2 := (totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne)
      (right_ne_zero_of_mul hne)) ▸ hmul i
    omega
  have hev := congrArg (eval (0 : σ → ℝ)) π.eq
  simp only [hterm0, Finset.sum_const_zero, zero_add, map_list_sum, List.map_map, map_neg,
    map_one] at hev
  have hnn : (0 : ℝ) ≤ (π.squares.map (eval (0 : σ → ℝ) ∘ fun p ↦ p ^ 2)).sum :=
    List.sum_nonneg fun r hr ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr; dsimp; rw [map_pow]; exact sq_nonneg _
  linarith

/-- **Proposition A.1** (`prop:cnf-poly`, `cnf-encoding.tex:104-110`): if there is a degree-`d`
Sum-of-Squares refutation of the 4-CNF formula `Circuit_s^CNF(f)`, then there is a degree-`(d + 7)`
(hence `O(d)`, and `≤ 8 * d` for every `d : ℕ`) Sum-of-Squares refutation of the polynomial system
`Circuit_s(f)`. -/
theorem cnf_to_poly_degree_reduction {n s d : ℕ} {f : BitString n → Bool}
    (href : SosRefutableInDegree (circuitCnfFormula s f) d) :
    SosRefutableInDegree (circuitFormula s f) (d + 7) ∧
    SosRefutableInDegree (circuitFormula s f) (8 * d) := by
  have hd7 := cnf_subst_refutation (ns_cnf_axiom_derivable f) href
  refine ⟨hd7, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have h1 : (1 : MvPolynomial (Lit (CircuitVar n 0)) ℝ) ∈ circuitFormula 0 f := by
        simp [circuitFormula_eq_append, circuitOutputAxioms_eq_dite]
      obtain ⟨mult, heq, hdeg⟩ := (ns_axiom h1 (d := 0) (by simp)).neg
      exact ⟨⟨mult, [], by simpa using heq⟩, SosProof.degree_le_iff.mpr ⟨hdeg, by simp⟩⟩
    · exact (not_sosRefutableInDegree_zero_of_pos_deg
        (fun _ ↦ cnf_formula_pos_totalDegree hs_pos f) href).elim
  · exact hd7.mono (by omega)

/-- **Corollary of Proposition A.1 and Theorem 1.1** (`cnf-encoding.tex:260-265`): for every
`ε > 0`, there exist `d ∈ ℕ` and `c > 0` such that for all `n, s ∈ ℕ` with `1 ≤ n` and `n ^ d ≤ s`
and every `f : {0, 1}^n → {0, 1}`, any Sum-of-Squares refutation of the 4-CNF encoding
`Circuit_s^CNF(f)` requires degree at least `c * s ^ (1 - ε)`. -/
theorem cnf_main_degree_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧
      ∀ (n s : ℕ), 1 ≤ n → n ^ d ≤ s → ∀ (f : BitString n → Bool)
        (π : SosRefutation (circuitCnfFormula s f)),
        c * (s : ℝ) ^ (1 - ε) ≤ (π.degree : ℝ) := by
  obtain ⟨d, c, hc, hmain⟩ := main_degree_lower_bound hε
  refine ⟨d, c / 8, by linarith, fun n s hn1 hns f π ↦ ?_⟩
  obtain ⟨π', hπ'⟩ := (cnf_to_poly_degree_reduction (d := π.degree) ⟨π, le_rfl⟩).2
  have h1 := hmain n s hn1 hns f π'
  have h2 : (π'.degree : ℝ) ≤ 8 * (π.degree : ℝ) := by exact_mod_cast hπ'
  linarith


end Papers.arxiv_2311_12994
