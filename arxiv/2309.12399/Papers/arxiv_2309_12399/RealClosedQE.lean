module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, Nicolás Ciancaglini,
   Guido Bellomo, Santiago Figueira, Ariel Bendersky, "Towards exact algorithmic proofs of
   maximal mutually unbiased bases sets in arbitrary integer dimension", arXiv:2309.12399,
   https://arxiv.org/abs/2309.12399. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability
public import TauCeti.ModelTheory.Order
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_12399.CauchyIndex
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Data.List.PermanencesMinusVariations
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
import TauCeti.ModelTheory.Algebra.OrderedRing.SignCondition
import TauCeti.ModelTheory.Algebra.Ring.MvPolynomial
import TauCeti.RingTheory.Polynomial.Subresultant.Signed

/-!
# Uniform Quantifier Elimination and Completeness for Real Closed Fields

This module formalizes Section 3 and Subsection 3.1 of
`arXiv:2309.12399`: the first-order language of ordered rings `L_or`, the first-order theory
`rcfTheory` of Real Closed Fields, Tarski's uniform quantifier elimination across all ordered
real closed fields, Tarski's completeness theorem (elementary equivalence of any two ordered real
closed fields), and the paper's concrete first-order examples (`eqn:exampleintro` and
`eqn:example`, `main.tex:73-76,124-126,145-150`).

## Main definitions

- `Papers.arxiv_2309_12399.L_or`: the first-order language `Language.ring.sum Language.order`
  of ordered rings.
- `Papers.arxiv_2309_12399.rcfTheory`: first-order axiomatization of Real Closed Ordered Fields
  in `L_or`.

## Main results

- `Papers.arxiv_2309_12399.exists_isQF_realize_iff_of_isRealClosed`: **uniform quantifier
  elimination for RCF** — every `L_or`-formula is equivalent, uniformly across all ordered real
  closed fields `R`, to a quantifier-free `L_or`-formula.
- `Papers.arxiv_2309_12399.isRealClosed_elementarilyEquivalent`: **elementary equivalence** of
  any two ordered real closed fields `R` and `S` (across arbitrary universes).
- `Papers.arxiv_2309_12399.rcfTheory_isComplete`: **Tarski's completeness theorem** —
  `rcfTheory` is a complete theory, so `rcfTheory ⊨ φ ↔ ℝ ⊨ φ` for every `L_or`-sentence `φ`.
- `Papers.arxiv_2309_12399.exampleIntro_semantics` and
  `Papers.arxiv_2309_12399.exampleQuadratic_qe_iff`: verification of `eqn:exampleintro` and
  `eqn:example`.
-/

public section

namespace Papers.arxiv_2309_12399

open FirstOrder FirstOrder.Language MvPolynomial Polynomial SignType
open scoped Matrix BigOperators

universe u v

/-- The first-order language of ordered rings `Language.ring.sum Language.order`. -/
abbrev L_or : Language := Language.ring.sum Language.order

section PseudoRemainder

variable {K : Type*} [CommRing K]

/-- One step of division-free pseudo-remainder with even leading-coefficient scaling:
multiplying `G` by `(P.coeff M)^2` and subtracting `(P.coeff M * G.coeff k) * X^(k - M) * P`
eliminates the degree-`k` term while keeping the scaling factor strictly positive in any ordered
field where `P.coeff M ≠ 0`. -/
private noncomputable def pseudoRemEvenAux (P : K[X]) (M : ℕ) :
    ℕ → K[X] → ℕ × K[X] × K[X]
  | 0, G => (0, 0, G)
  | bound + 1, G =>
    if M ≤ bound + 1 then
      let a := P.coeff M
      let c := G.coeff (bound + 1)
      let G' := Polynomial.C (a ^ 2) * G -
        Polynomial.C (a * c) * Polynomial.X ^ (bound + 1 - M) * P
      let res := pseudoRemEvenAux P M bound G'
      (res.1 + 1,
        res.2.1 + Polynomial.C (a ^ (2 * res.1)) * Polynomial.C (a * c) *
          Polynomial.X ^ (bound + 1 - M),
        res.2.2)
    else (0, 0, G)

private theorem pseudoRemEvenAux_spec (P : K[X]) {M : ℕ} (hMpos : 1 ≤ M)
    (hPdeg : ∀ k, M < k → P.coeff k = 0) :
    ∀ (bound : ℕ) (G : K[X]), (∀ k, bound < k → G.coeff k = 0) →
      let res := pseudoRemEvenAux P M bound G
      Polynomial.C (P.coeff M ^ (2 * res.1)) * G = res.2.1 * P + res.2.2 ∧
      (∀ k, M ≤ k → res.2.2.coeff k = 0) := by
  intro bound
  induction bound with
  | zero =>
    intro G hG
    simp only [pseudoRemEvenAux, mul_zero, pow_zero, map_one, one_mul, zero_mul, zero_add]
    exact ⟨trivial, fun k hk => hG k (by omega)⟩
  | succ b ih =>
    intro G hG
    by_cases hM : M ≤ b + 1
    · dsimp only [pseudoRemEvenAux]
      rw [ite_eq_left hM]
      set a := P.coeff M
      set c := G.coeff (b + 1)
      set G' := Polynomial.C (a ^ 2) * G -
        Polynomial.C (a * c) * Polynomial.X ^ (b + 1 - M) * P
      have hG' : ∀ k, b < k → G'.coeff k = 0 := by
        intro k hk
        have hX : (Polynomial.C (a * c) * Polynomial.X ^ (b + 1 - M) * P).coeff k =
            a * c * P.coeff (k - (b + 1 - M)) := by
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          have hk' : b + 1 - M ≤ k := by omega
          simp [hk']
        simp only [G', Polynomial.coeff_sub, Polynomial.coeff_C_mul, hX]
        by_cases hkb : k = b + 1
        · subst hkb
          have hsub : b + 1 - (b + 1 - M) = M := by omega
          rw [hsub]
          change a ^ 2 * c - a * c * a = 0
          ring
        · have hkgt : b + 1 < k := by omega
          have hsub : M < k - (b + 1 - M) := by omega
          rw [hG k hkgt, hPdeg _ hsub]
          ring
      obtain ⟨heq, hrem⟩ := ih G' hG'
      set res := pseudoRemEvenAux P M b G'
      refine ⟨?_, hrem⟩
      have hpow : Polynomial.C (a ^ (2 * (res.1 + 1))) =
          Polynomial.C (a ^ (2 * res.1)) * Polynomial.C (a ^ 2) := by
        rw [← map_mul, ← pow_add, show 2 * (res.1 + 1) = 2 * res.1 + 2 by omega]
      have hG'def : Polynomial.C (a ^ 2) * G =
          G' + Polynomial.C (a * c) * Polynomial.X ^ (b + 1 - M) * P := by
        simp [G']
      calc
        Polynomial.C (a ^ (2 * (res.1 + 1))) * G
          = Polynomial.C (a ^ (2 * res.1)) * (Polynomial.C (a ^ 2) * G) := by
            rw [hpow, mul_assoc]
        _ = Polynomial.C (a ^ (2 * res.1)) * G' +
            Polynomial.C (a ^ (2 * res.1)) *
              (Polynomial.C (a * c) * Polynomial.X ^ (b + 1 - M) * P) := by
            rw [hG'def, mul_add]
        _ = (res.2.1 + Polynomial.C (a ^ (2 * res.1)) * Polynomial.C (a * c) *
              Polynomial.X ^ (b + 1 - M)) * P + res.2.2 := by
            rw [heq]
            ring
    · dsimp only [pseudoRemEvenAux]
      rw [ite_eq_right hM]
      simp only [mul_zero, pow_zero, map_one, one_mul, zero_mul, zero_add]
      exact ⟨trivial, fun k hk => hG k (by omega)⟩

end PseudoRemainder

section UniformSignDetermination

/-- Any ordered real closed field computes the Tarski query of `(A.map f, B.map f)` from the
signs of a fixed finite family of integer polynomials (independent of the field `R` and the
evaluation point `w`), provided `A` has fixed leading degree `M` with `f (A.coeff M) ≠ 0`. -/
private theorem exists_tarskiQuery_eq_of_sign {β : Type*}
    (A B : (MvPolynomial β ℤ)[X]) (M : ℕ) (hAdeg : ∀ k, M < k → A.coeff k = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → MvPolynomial β ℤ) (F : (ι → SignType) → ℤ),
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (w : β → R),
        (1 ≤ M → MvPolynomial.aeval w (A.coeff M) ≠ 0) →
        Polynomial.tarskiQuery (A.map (MvPolynomial.aeval w).toRingHom)
          (B.map (MvPolynomial.aeval w).toRingHom) =
          F (fun i => SignType.sign (MvPolynomial.aeval w (H i))) := by
  by_cases hM : M = 0
  · subst hM
    refine ⟨Empty, inferInstance, Empty.elim, fun _ => 0, fun R _ _ _ _ w _ => ?_⟩
    have hdeg0 : (A.map (MvPolynomial.aeval w).toRingHom).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [Polynomial.coeff_map, hAdeg k hk, map_zero])
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.tarskiQuery_C_left]
  · have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    let G := A.derivative * B
    let res := pseudoRemEvenAux A M G.natDegree G
    let s := res.1
    let U := res.2.1
    let Rem := res.2.2
    have hspec := pseudoRemEvenAux_spec A hMpos hAdeg G.natDegree G
      (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk)
    have hEq : Polynomial.C (A.coeff M ^ (2 * s)) * G = U * A + Rem := hspec.1
    have hRemDeg : ∀ k, M ≤ k → Rem.coeff k = 0 := hspec.2
    -- Finite family of polynomials: coefficients of `Rem` below `M`, plus all `signedPsc` entries
    -- for every candidate degree `dr < M` and index `j ≤ M`.
    let ι := Fin M ⊕ (Fin M × Fin (M + 1))
    let H : ι → MvPolynomial β ℤ := Sum.elim
      (fun k => Rem.coeff k.1)
      (fun p => Polynomial.signedPsc A Rem M p.1.1 p.2.1)
    let F : (ι → SignType) → ℤ := fun σ =>
      match (List.range M).reverse.find? (fun k =>
          if hk : k < M then decide (σ (Sum.inl ⟨k, hk⟩) ≠ 0) else false) with
      | none => 0
      | some dr =>
        if hdr : dr < M then
          ((List.range (M + 1)).reverse.map (fun j =>
            if hj : j < M + 1 then σ (Sum.inr (⟨dr, hdr⟩, ⟨j, hj⟩)) else 0
          )).permanencesMinusVariations
        else 0
    refine ⟨ι, inferInstance, H, F, fun R _ _ _ _ w hlc => ?_⟩
    set f : MvPolynomial β ℤ →+* R := (MvPolynomial.aeval w).toRingHom
    set p : R[X] := A.map f
    set g : R[X] := B.map f
    set r : R[X] := Rem.map f
    have hlcR : p.coeff M ≠ 0 := by
      rw [Polynomial.coeff_map]
      exact hlc hMpos
    have hp_natDeg : p.natDegree = M := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [Polynomial.coeff_map, hAdeg k hk, map_zero]
      · exact hlcR
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, Polynomial.coeff_zero] at hlcR
      exact hlcR rfl
    have hpos : (0 : R) < f (A.coeff M) ^ (2 * s) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (hlc hMpos)) s
    have hmapEq : Polynomial.C (f (A.coeff M) ^ (2 * s)) * (p.derivative * g) =
        U.map f * p + r := by
      have h1 := congrArg (Polynomial.map f) hEq
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, G] at h1
      simpa [p, g, r, Polynomial.derivative_map] using h1
    have hr_deg_lt : r.degree < p.degree := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hp_ne]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp_ne]
        norm_cast
        rw [hp_natDeg]
        have hrle : r.natDegree ≤ M - 1 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          rw [Polynomial.coeff_map, hRemDeg k (by omega), map_zero]
        omega
    have hrmod_self : r % p = r := (Polynomial.mod_eq_self_iff hp_ne).mpr hr_deg_lt
    have htaq : Polynomial.tarskiQuery p g = localCauchyIndex p r := by
      rw [← localCauchyIndex_derivative_mul]
      have hscale := localCauchyIndex_C_mul_right (f (A.coeff M) ^ (2 * s)) p
        (p.derivative * g)
      rw [sign_pos hpos, SignType.coe_one, one_mul] at hscale
      rw [← hscale, hmapEq, ← localCauchyIndex_mod]
      have hrmod : (U.map f * p + r) % p = r := by
        set q := (U.map f * p + r) / p
        set rem := (U.map f * p + r) % p
        have hdiv := EuclideanDomain.div_add_mod (U.map f * p + r) p
        have hrem_lt : rem.degree < p.degree := Polynomial.degree_mod_lt _ hp_ne
        have hsub : p * (q - U.map f) = r - rem := by
          have : p * q + rem = U.map f * p + r := hdiv
          linear_combination this
        have hqU : q - U.map f = 0 := by
          by_contra hne
          have hdeg_lhs : p.degree ≤ (p * (q - U.map f)).degree :=
            Polynomial.degree_le_mul_left p hne
          have hdeg_rhs : (r - rem).degree < p.degree :=
            lt_of_le_of_lt (Polynomial.degree_sub_le r rem) (max_lt hr_deg_lt hrem_lt)
          rw [hsub] at hdeg_lhs
          exact not_lt_of_ge hdeg_lhs hdeg_rhs
        have : r - rem = 0 := by rw [← hsub, hqU, mul_zero]
        exact (sub_eq_zero.mp this).symm
      rw [hrmod]
    rw [htaq]
    -- Match the `find?` computation in `F` to `r = 0` vs `r ≠ 0` with `dr = r.natDegree`.
    let pred : ℕ → Bool := fun k =>
      if hk : k < M then decide (SignType.sign (f (Rem.coeff k)) ≠ 0) else false
    have hpred_iff : ∀ k, k < M → (pred k = true ↔ r.coeff k ≠ 0) := by
      intro k hk
      simp only [pred, hk, ↓reduceDIte, decide_eq_true_eq, ne_eq, sign_eq_zero_iff, r,
        Polynomial.coeff_map]
    dsimp only [F, H]
    have hpred_eq : (fun k => if hk : k < M then
        decide (SignType.sign (MvPolynomial.aeval w (Sum.elim (fun k : Fin M => Rem.coeff k.1)
          (fun p : Fin M × Fin (M + 1) => Polynomial.signedPsc A Rem M p.1.1 p.2.1)
          (Sum.inl ⟨k, hk⟩))) ≠ 0) else false) = pred := rfl
    rw [hpred_eq]
    by_cases hr0 : r = 0
    · have hfind : (List.range M).reverse.find? pred = none := by
        rw [List.find?_eq_none]
        intro k hk
        have hkM : k < M := List.mem_range.mp (List.mem_reverse.mp hk)
        simp [hpred_iff k hkM, hr0]
      rw [hfind, hr0]
      simp
    · rw [localCauchyIndex_eq_pmv_signedPsc_mod, hrmod_self, hp_natDeg]
      have hdr : r.natDegree < M := by
        have hrle : r.natDegree ≤ M - 1 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          rw [Polynomial.coeff_map, hRemDeg k (by omega), map_zero]
        omega
      have hfind : (List.range M).reverse.find? pred = some r.natDegree := by
        rw [List.find?_eq_some_iff_append]
        refine ⟨(hpred_iff r.natDegree hdr).mpr (Polynomial.leadingCoeff_ne_zero.mpr hr0),
          (List.range (M - 1 - r.natDegree)).reverse.map (· + (r.natDegree + 1)),
          (List.range r.natDegree).reverse, ?_, ?_⟩
        · have hsplit : List.range M = List.range r.natDegree ++ [r.natDegree] ++
              (List.range (M - 1 - r.natDegree)).map (· + (r.natDegree + 1)) := by
            have h1 : M = r.natDegree + 1 + (M - 1 - r.natDegree) := by omega
            conv_lhs => rw [h1, List.range_add, List.range_succ]
            simp [List.append_assoc, Nat.add_comm]
          rw [hsplit]
          simp [List.reverse_append, List.map_reverse, List.append_assoc]
        · intro k hk
          rw [List.mem_map] at hk
          obtain ⟨t, ht, rfl⟩ := hk
          have htlt : t < M - 1 - r.natDegree := List.mem_range.mp (List.mem_reverse.mp ht)
          have hgt : r.natDegree < t + (r.natDegree + 1) := by omega
          have hltM : t + (r.natDegree + 1) < M := by omega
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hpred_iff _ hltM, not_not]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [hfind]
      dsimp only
      rw [dite_eq_left hdr, ← List.permanencesMinusVariations_map_sign]
      congr 1
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hjlt : j < M + 1 := List.mem_range.mp (List.mem_reverse.mp hj)
      simp only [Function.comp_apply, hjlt, ↓reduceDIte, p, r, Polynomial.signedPsc_map_map,
        Sum.elim_inr]
      rfl

/-- Beyond `B = (∑ r ∈ p.roots.toFinset, |r|) + 1`, any divisor `q ≠ 0` of `p` has the sign of its
leading coefficient at `B`, and of `q.leadingCoeff * (-1)^q.natDegree` at `-B`. -/
private theorem sign_eval_outer_samples {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {p q : R[X]} (hp : p ≠ 0)
    (hdvd : q ∣ p) :
    let B : R := (∑ r ∈ p.roots.toFinset, |r|) + 1
    SignType.sign (q.eval B) = SignType.sign q.leadingCoeff ∧
    SignType.sign (q.eval (-B)) = SignType.sign (q.leadingCoeff * (-1) ^ q.natDegree) := by
  intro B
  have hbound : ∀ r : R, q.eval r = 0 → -B < r ∧ r < B := by
    intro r hr
    have hrp : r ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hr
    have hle : |r| ≤ ∑ z ∈ p.roots.toFinset, |z| :=
      Finset.single_le_sum (fun z _ => abs_nonneg z) hrp
    have h1 := neg_abs_le r
    have h2 := le_abs_self r
    constructor <;> linarith
  constructor
  · obtain ⟨C, hC⟩ := Polynomial.exists_sign_atTop q
    let x := max B (C + 1)
    have hBx : B ≤ x := le_max_left _ _
    have hCx : C < x := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [signEvalConst q hBx (fun z hz hz0 => by linarith [(hbound z hz0).2, hz.1]), hC x hCx]
  · obtain ⟨C, hC⟩ := Polynomial.exists_sign_atBot q
    let x := min (-B) (C - 1)
    have hxB : x ≤ -B := min_le_left _ _
    have hxC : x < C := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    rw [← signEvalConst q hxB (fun z hz hz0 => by linarith [(hbound z hz0).1, hz.2]), hC x hxC]

/-- **Uniform single-variable sign-realizability elimination** over all ordered real closed fields:
for any fixed family of polynomials `Q : Fin m → (MvPolynomial β ℤ)[X]` and target sign vector
`σ : Fin m → SignType`, the existence of a point `t ∈ R` realizing `σ` is equivalent (uniformly in
every ordered real closed field `R`) to a sign condition on a fixed finite family of integer
polynomials in `β`. -/
private theorem exists_sign_realizable_iff_sign {β : Type*} {m : ℕ}
    (Q : Fin m → (MvPolynomial β ℤ)[X]) (σ : Fin m → SignType) :
    ∃ (ι : Type) (_ : Fintype ι) (G : ι → MvPolynomial β ℤ) (Ψ : (ι → SignType) → Prop),
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (w : β → R),
        (∃ t : R, ∀ j : Fin m,
            SignType.sign (((Q j).map (MvPolynomial.aeval w).toRingHom).eval t) = σ j) ↔
          Ψ (fun i => SignType.sign (MvPolynomial.aeval w (G i))) := by
  classical
  let D : ℕ := Finset.univ.sup fun j : Fin m => (Q j).natDegree
  have hQdeg : ∀ j : Fin m, ∀ k, D < k → (Q j).coeff k = 0 := fun j k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Finset.le_sup (f := fun j => (Q j).natDegree) (Finset.mem_univ j)) hk)
  -- Degree profile `δ : Fin m → Option (Fin (D + 1))`.
  let Profile := Fin m → Option (Fin (D + 1))
  let Qδ (δ : Profile) (j : Fin m) : (MvPolynomial β ℤ)[X] :=
    match δ j with
    | none => 0
    | some d => ∑ k ∈ Finset.range (d.1 + 1), Polynomial.C ((Q j).coeff k) * Polynomial.X ^ k
  let active (δ : Profile) : Finset (Fin m) := Finset.univ.filter fun j => (δ j).isSome
  let Pδ (δ : Profile) : (MvPolynomial β ℤ)[X] := ∏ j ∈ active δ, Qδ δ j
  let Nδ (δ : Profile) : ℕ := ∑ j ∈ active δ, match δ j with | none => 0 | some d => d.1
  have hQδ_coeff_gt : ∀ (δ : Profile) (j : Fin m) (d : Fin (D + 1)), δ j = some d →
      ∀ k, d.1 < k → (Qδ δ j).coeff k = 0 := by
    intro δ j d hd k hk
    dsimp only [Qδ]
    rw [hd, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun r hr => by
      have hrlt : r < d.1 + 1 := Finset.mem_range.mp hr
      simp [Polynomial.lcoeff_apply, show k ≠ r by omega]
  have hQδ_coeff_top : ∀ (δ : Profile) (j : Fin m) (d : Fin (D + 1)), δ j = some d →
      (Qδ δ j).coeff d.1 = (Q j).coeff d.1 := by
    intro δ j d hd
    dsimp only [Qδ]
    rw [hd, ← Polynomial.lcoeff_apply, map_sum]
    rw [Finset.sum_eq_single d.1]
    · simp [Polynomial.lcoeff_apply]
    · intro r _ hrd
      simp [Polynomial.lcoeff_apply, Ne.symm hrd]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d.1)) h
  -- Degree upper bound for `Pδ` and `Pδ.derivative`.
  have hPδ_deg : ∀ (δ : Profile) (k : ℕ), Nδ δ < k → (Pδ δ).coeff k = 0 := by
    intro δ k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) (lt_of_le_of_lt ?_ hk)
    refine Finset.sum_le_sum fun j hj => ?_
    have his : (δ j).isSome := (Finset.mem_filter.mp hj).2
    cases hdj : δ j with
    | none => simp [hdj] at his
    | some d =>
      exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => hQδ_coeff_gt δ j d hdj r hr
  have hPδ'_deg : ∀ (δ : Profile) (k : ℕ), Nδ δ - 1 < k → (Pδ δ).derivative.coeff k = 0 := by
    intro δ k hk
    rw [Polynomial.coeff_derivative]
    by_cases h0 : Nδ δ = 0
    · have h1 : Nδ δ < k + 1 := by omega
      rw [hPδ_deg δ (k + 1) h1, zero_mul]
    · have h1 : Nδ δ < k + 1 := by omega
      rw [hPδ_deg δ (k + 1) h1, zero_mul]
  -- For each profile `δ` and exponent tuple `e : Fin m → Fin 3`, apply
  -- `exists_tarskiQuery_eq_of_sign` to both `Pδ δ` and `(Pδ δ).derivative`.
  let Gprod (δ : Profile) (e : Fin m → Fin 3) : (MvPolynomial β ℤ)[X] :=
    ∏ j : Fin m, Qδ δ j ^ (e j).1
  have hT1 : ∀ (δ : Profile) (e : Fin m → Fin 3),
      ∃ (ι : Type) (_ : Fintype ι) (H : ι → MvPolynomial β ℤ) (F : (ι → SignType) → ℤ),
        ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
          (w : β → R),
          (1 ≤ Nδ δ → MvPolynomial.aeval w ((Pδ δ).coeff (Nδ δ)) ≠ 0) →
          Polynomial.tarskiQuery ((Pδ δ).map (MvPolynomial.aeval w).toRingHom)
            ((Gprod δ e).map (MvPolynomial.aeval w).toRingHom) =
            F (fun i => SignType.sign (MvPolynomial.aeval w (H i))) := fun δ e =>
    exists_tarskiQuery_eq_of_sign (Pδ δ) (Gprod δ e) (Nδ δ) (hPδ_deg δ)
  have hT2 : ∀ (δ : Profile) (e : Fin m → Fin 3),
      ∃ (ι : Type) (_ : Fintype ι) (H : ι → MvPolynomial β ℤ) (F : (ι → SignType) → ℤ),
        ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
          (w : β → R),
          (1 ≤ Nδ δ - 1 → MvPolynomial.aeval w ((Pδ δ).derivative.coeff (Nδ δ - 1)) ≠ 0) →
          Polynomial.tarskiQuery ((Pδ δ).derivative.map (MvPolynomial.aeval w).toRingHom)
            ((Gprod δ e).map (MvPolynomial.aeval w).toRingHom) =
            F (fun i => SignType.sign (MvPolynomial.aeval w (H i))) := fun δ e =>
    exists_tarskiQuery_eq_of_sign (Pδ δ).derivative (Gprod δ e) (Nδ δ - 1) (hPδ'_deg δ)
  choose ι₁ inst₁ H₁ F₁ hF₁ using hT1
  choose ι₂ inst₂ H₂ F₂ hF₂ using hT2
  -- Combine all polynomials into one finite disjoint union `ι`.
  let ι := (Fin m × Fin (D + 1)) ⊕
    (Σ p : Profile × (Fin m → Fin 3), ι₁ p.1 p.2) ⊕
    (Σ p : Profile × (Fin m → Fin 3), ι₂ p.1 p.2)
  let G : ι → MvPolynomial β ℤ := Sum.elim
    (fun p => (Q p.1).coeff p.2.1)
    (Sum.elim
      (fun x => H₁ x.1.1 x.1.2 x.2)
      (fun x => H₂ x.1.1 x.1.2 x.2))
  let matchProf (δ : Profile) (s : ι → SignType) : Prop :=
    ∀ j : Fin m, match δ j with
      | none => ∀ k : Fin (D + 1), s (Sum.inl (j, k)) = 0
      | some d => s (Sum.inl (j, d)) ≠ 0 ∧ ∀ k : Fin (D + 1), d.1 < k.1 → s (Sum.inl (j, k)) = 0
  let Ψ : (ι → SignType) → Prop := fun s =>
    ∃ δ : Profile, matchProf δ s ∧
      (0 < (TauCeti.SignDetermination.fullInverse (Fin m) *ᵥ
          (fun e => (F₁ δ e (fun i => s (Sum.inr (Sum.inl ⟨(δ, e), i⟩))) : ℚ))) σ ∨
       (1 ≤ Nδ δ ∧ 0 < (TauCeti.SignDetermination.fullInverse (Fin m) *ᵥ
          (fun e => (F₂ δ e (fun i => s (Sum.inr (Sum.inr ⟨(δ, e), i⟩))) : ℚ))) σ) ∨
       (∀ j : Fin m, (match δ j with | none => 0 | some d => s (Sum.inl (j, d))) = σ j) ∨
       (∀ j : Fin m, (match δ j with
         | none => 0
         | some d => s (Sum.inl (j, d)) * (-1 : SignType) ^ d.1) = σ j))
  refine ⟨ι, inferInstance, G, Ψ, fun R _ _ _ _ w => ?_⟩
  set f : MvPolynomial β ℤ →+* R := (MvPolynomial.aeval w).toRingHom
  set q : Fin m → R[X] := fun j => (Q j).map f
  let s : ι → SignType := fun i => SignType.sign (f (G i))
  -- Construct the unique true degree profile `δ₀` of `q`.
  have hq_deg_le : ∀ j : Fin m, q j = 0 ∨ (q j).natDegree < D + 1 := fun j => by
    by_cases h0 : q j = 0
    · exact Or.inl h0
    · right
      have hle : (q j).natDegree ≤ D := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [Polynomial.coeff_map, hQdeg j k hk, map_zero]
      omega
  let δ₀ : Profile := fun j =>
    if h0 : q j = 0 then none
    else some ⟨(q j).natDegree, (hq_deg_le j).resolve_left h0⟩
  have hmatch₀ : matchProf δ₀ s := by
    intro j
    by_cases h0 : q j = 0
    · simp only [δ₀, h0, ↓reduceDIte]
      intro k
      have hk0 : (q j).coeff k.1 = 0 := by rw [h0, Polynomial.coeff_zero]
      simpa [s, G, q, Polynomial.coeff_map] using hk0
    · simp only [δ₀, h0, ↓reduceDIte]
      refine ⟨?_, fun k hk => ?_⟩
      · simp only [s, G, Sum.elim_inl, ne_eq, sign_eq_zero_iff]
        have hlc : (q j).coeff (q j).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
        rwa [← Polynomial.coeff_map]
      · have hk0 : (q j).coeff k.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
        simpa [s, G, q, Polynomial.coeff_map] using hk0
  have hmatch_unique : ∀ δ : Profile, matchProf δ s → δ = δ₀ := by
    intro δ hδ
    funext j
    have hj := hδ j
    have hj₀ := hmatch₀ j
    cases hdj : δ j with
    | none =>
      rw [hdj] at hj
      cases hdj₀ : δ₀ j with
      | none => rfl
      | some d₀ =>
        rw [hdj₀] at hj₀
        exact absurd (hj d₀) hj₀.1
    | some d =>
      rw [hdj] at hj
      cases hdj₀ : δ₀ j with
      | none =>
        rw [hdj₀] at hj₀
        exact absurd (hj₀ d) hj.1
      | some d₀ =>
        rw [hdj₀] at hj₀
        congr 1
        apply Fin.ext
        rcases lt_trichotomy d.1 d₀.1 with hlt | heq | hgt
        · exact absurd (hj.2 d₀ hlt) hj₀.1
        · exact heq
        · exact absurd (hj₀.2 d hgt) hj.1
  -- Show `(Qδ δ₀ j).map f = q j` and `(Pδ δ₀).map f = sampleProduct q`.
  have hQδ_map : ∀ j : Fin m, (Qδ δ₀ j).map f = q j := by
    intro j
    by_cases h0 : q j = 0
    · simp [δ₀, h0, Qδ]
    · simp only [δ₀, h0, ↓reduceDIte, Qδ]
      ext k
      rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_map]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k ≤ (q j).natDegree
      · rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hrk; simp [Ne.symm hrk]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · have hsum0 : ∑ x ∈ Finset.range ((q j).natDegree + 1),
            (if k = x then (Q j).coeff x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have := Finset.mem_range.mp hx
            simp [show k ≠ x by omega]
        rw [hsum0, map_zero]
        have := Polynomial.coeff_eq_zero_of_natDegree_lt (show (q j).natDegree < k by omega)
        simpa [q, Polynomial.coeff_map] using this.symm
  have hPδ_map : (Pδ δ₀).map f = localSampleProduct q := by
    classical
    rw [localSampleProduct_def]
    simp only [Pδ, Polynomial.map_prod, active]
    refine Finset.prod_congr ?_ (fun j _ => hQδ_map j)
    ext j
    simp [δ₀]
  have hPδ_natDeg : ((Pδ δ₀).map f).natDegree = Nδ δ₀ := by
    have hact_eq : (Finset.univ.filter fun j => q j ≠ 0) = active δ₀ := by
      ext j; simp [active, δ₀]
    have hprod_eq : (Pδ δ₀).map f = ∏ j ∈ active δ₀, q j := by
      simp only [Pδ, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun j _ => hQδ_map j
    have hne_act : ∀ j ∈ active δ₀, q j ≠ 0 := fun j hj => by
      have : (δ₀ j).isSome = true := (Finset.mem_filter.mp hj).2
      simpa [δ₀] using this
    rw [hprod_eq, Polynomial.natDegree_prod _ _ hne_act]
    simp only [Nδ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : q j ≠ 0 := hne_act j hj
    simp [δ₀, hne]
  have hPδ_lc : f ((Pδ δ₀).coeff (Nδ δ₀)) ≠ 0 := by
    rw [← Polynomial.coeff_map, ← hPδ_natDeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (hPδ_map ▸ localSampleProduct_ne_zero q)
  have hPδ'_lc : 1 ≤ Nδ δ₀ - 1 → f ((Pδ δ₀).derivative.coeff (Nδ δ₀ - 1)) ≠ 0 := by
    intro hN
    rw [← Polynomial.coeff_map, ← Polynomial.derivative_map, Polynomial.coeff_derivative,
      show Nδ δ₀ - 1 + 1 = Nδ δ₀ by omega, Polynomial.coeff_map]
    refine mul_ne_zero hPδ_lc ?_
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (by omega)
  -- Compare Tarski queries via `hF₁` and `hF₂`.
  have hGprod_map : ∀ e : Fin m → Fin 3,
      (Gprod δ₀ e).map f = ∏ j : Fin m, q j ^ (e j).1 := fun e => by
    simp only [Gprod, Polynomial.map_prod, Polynomial.map_pow, hQδ_map]
  have hroot_P :
      (0 < (TauCeti.SignDetermination.fullInverse (Fin m) *ᵥ
        (fun e => (F₁ δ₀ e (fun i => s (Sum.inr (Sum.inl ⟨(δ₀, e), i⟩))) : ℚ))) σ) ↔
      ∃ y ∈ ((Pδ δ₀).map f).roots.toFinset, ∀ j, SignType.sign ((q j).eval y) = σ j := by
    have heq : (fun e => (F₁ δ₀ e (fun i => s (Sum.inr (Sum.inl ⟨(δ₀, e), i⟩))) : ℚ)) =
        fun e => (Polynomial.tarskiQuery ((Pδ δ₀).map f) (∏ j, q j ^ (e j).1) : ℚ) := by
      funext e
      congr 1
      rw [← hGprod_map e]
      exact (hF₁ δ₀ e R w (fun _ => hPδ_lc)).symm
    rw [heq, Polynomial.fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos]
  have hroot_P' :
      (1 ≤ Nδ δ₀ ∧ 0 < (TauCeti.SignDetermination.fullInverse (Fin m) *ᵥ
        (fun e => (F₂ δ₀ e (fun i => s (Sum.inr (Sum.inr ⟨(δ₀, e), i⟩))) : ℚ))) σ) ↔
      ∃ y ∈ ((Pδ δ₀).map f).derivative.roots.toFinset,
        ∀ j, SignType.sign ((q j).eval y) = σ j := by
    by_cases hN0 : Nδ δ₀ = 0
    · have hder0 : ((Pδ δ₀).map f).derivative = 0 :=
        Polynomial.derivative_eq_zero.mpr (by omega)
      simp [hN0, hder0]
    · have hN1 : 1 ≤ Nδ δ₀ := Nat.one_le_iff_ne_zero.mpr hN0
      have heq : (fun e => (F₂ δ₀ e (fun i => s (Sum.inr (Sum.inr ⟨(δ₀, e), i⟩))) : ℚ)) =
          fun e => (Polynomial.tarskiQuery ((Pδ δ₀).map f).derivative
            (∏ j, q j ^ (e j).1) : ℚ) := by
        funext e
        congr 1
        rw [Polynomial.derivative_map, ← hGprod_map e]
        exact (hF₂ δ₀ e R w hPδ'_lc).symm
      rw [heq, Polynomial.fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos]
      exact and_iff_right hN1
  -- Outer sample equivalences (`+B` and `-B`).
  let B : R := (∑ r ∈ ((Pδ δ₀).map f).roots.toFinset, |r|) + 1
  have houter_pos :
      (∀ j : Fin m, (match δ₀ j with | none => 0 | some d => s (Sum.inl (j, d))) = σ j) ↔
      (∀ j : Fin m, SignType.sign ((q j).eval B) = σ j) := by
    refine forall_congr' fun j => ?_
    by_cases h0 : q j = 0
    · simp [δ₀, h0]
    · have hdvd : q j ∣ (Pδ δ₀).map f := by
        rw [hPδ_map]
        exact dvd_localSampleProduct q h0
      have hB := (sign_eval_outer_samples
        (hPδ_map ▸ localSampleProduct_ne_zero q) hdvd).1
      simp only [δ₀, h0, ↓reduceDIte, s, G, Sum.elim_inl]
      have hlcq : f ((Q j).coeff (q j).natDegree) = (q j).leadingCoeff := by
        rw [← Polynomial.coeff_map, Polynomial.leadingCoeff]
      rw [hlcq, hB]
  have houter_neg :
      (∀ j : Fin m, (match δ₀ j with
        | none => 0
        | some d => s (Sum.inl (j, d)) * (-1 : SignType) ^ d.1) = σ j) ↔
      (∀ j : Fin m, SignType.sign ((q j).eval (-B)) = σ j) := by
    refine forall_congr' fun j => ?_
    by_cases h0 : q j = 0
    · simp [δ₀, h0]
    · have hdvd : q j ∣ (Pδ δ₀).map f := by
        rw [hPδ_map]
        exact dvd_localSampleProduct q h0
      have hB := (sign_eval_outer_samples
        (hPδ_map ▸ localSampleProduct_ne_zero q) hdvd).2
      simp only [δ₀, h0, ↓reduceDIte, s, G, Sum.elim_inl]
      have hlcq : f ((Q j).coeff (q j).natDegree) = (q j).leadingCoeff := by
        rw [← Polynomial.coeff_map, Polynomial.leadingCoeff]
      rw [hlcq, hB, sign_mul, sign_pow, Left.sign_neg, sign_one]
  -- Assemble the equivalence via `exists_sample_sign_eq`.
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨δ₀, hmatch₀, ?_⟩
    obtain ⟨y, hy, hsign⟩ := exists_sample_sign_eq q t
    rw [← hPδ_map] at hy
    have hy' : ∀ j, SignType.sign ((q j).eval y) = σ j := fun j => (hsign j).trans (ht j)
    rcases hy with hy | hy | rfl | rfl
    · exact Or.inl (hroot_P.mpr ⟨y, hy, hy'⟩)
    · exact Or.inr (Or.inl (hroot_P'.mpr ⟨y, hy, hy'⟩))
    · exact Or.inr (Or.inr (Or.inr (houter_neg.mpr hy')))
    · exact Or.inr (Or.inr (Or.inl (houter_pos.mpr hy')))
  · rintro ⟨δ, hδ, hcase⟩
    have := hmatch_unique δ hδ
    subst this
    rcases hcase with h | h | h | h
    · obtain ⟨y, -, hy⟩ := hroot_P.mp h
      exact ⟨y, hy⟩
    · obtain ⟨y, -, hy⟩ := hroot_P'.mp h
      exact ⟨y, hy⟩
    · exact ⟨B, houter_pos.mp h⟩
    · exact ⟨-B, houter_neg.mp h⟩

end UniformSignDetermination

section UniformQE

/-- Eliminating a single existential quantifier from a quantifier-free `L_or`-formula, uniformly
across all ordered real closed fields in universe `u`. -/
private theorem exists_isQF_realize_ex_iff_of_isRealClosed {α : Type*} {n : ℕ}
    {φ : L_or.BoundedFormula α (n + 1)} (hφ : φ.IsQF) :
    ∃ ψ : L_or.BoundedFormula α n, ψ.IsQF ∧
      ∀ (R : Type u) [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
        [LinearOrder R] [IsStrictOrderedRing R] [L_or.OrderedStructure R] [IsRealClosed R]
        (v : α → R) (xs : Fin n → R),
        φ.ex.Realize v xs ↔ ψ.Realize v xs := by
  classical
  obtain ⟨m, p, Φ, hp⟩ := BoundedFormula.IsQF.exists_realize_iff_sign.{u, _} hφ
  -- Reindex `α ⊕ Fin (n + 1)` as `Option (α ⊕ Fin n)` sending `Sum.inr (Fin.last n) ↦ none`.
  let e : α ⊕ Fin (n + 1) ≃ Option (α ⊕ Fin n) :=
    { toFun := Sum.elim (fun a => some (Sum.inl a))
        (Fin.lastCases none fun i => some (Sum.inr i))
      invFun := Option.elim' (Sum.inr (Fin.last n))
        (Sum.elim Sum.inl fun i => Sum.inr i.castSucc)
      left_inv := fun x => by
        rcases x with a | i
        · rfl
        · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun x => by
        rcases x with _ | (a | i) <;> simp }
  let Q : Fin m → (MvPolynomial (α ⊕ Fin n) ℤ)[X] :=
    fun j => MvPolynomial.optionEquivLeft ℤ (α ⊕ Fin n) (MvPolynomial.rename e (p j))
  have hQeval : ∀ (R : Type u) [CommRing R] (v : α → R) (xs : Fin n → R) (t : R) (j : Fin m),
      ((Q j).map (MvPolynomial.aeval (Sum.elim v xs)).toRingHom).eval t =
        MvPolynomial.aeval (Sum.elim v (Fin.snoc xs t)) (p j) := by
    intro R _ v xs t j
    have hcomp : Option.elim' t (Sum.elim v xs) ∘ e = Sum.elim v (Fin.snoc xs t) := by
      ext x
      rcases x with a | i
      · rfl
      · refine Fin.lastCases ?_ (fun r => ?_) i <;> simp [e]
    let f : MvPolynomial (α ⊕ Fin n) ℤ →+* R := (MvPolynomial.aeval (Sum.elim v xs)).toRingHom
    have h1 : ∀ q : MvPolynomial (Option (α ⊕ Fin n)) ℤ,
        ((MvPolynomial.optionEquivLeft ℤ (α ⊕ Fin n) q).map f).eval t =
          MvPolynomial.aeval (Option.elim' t (Sum.elim v xs)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [f]
      | add q₁ q₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂, map_add]
      | mul_X q₁ x ih =>
        rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, map_mul]
        cases x with
        | none => simp [MvPolynomial.optionEquivLeft_X_none]
        | some b => simp [f, MvPolynomial.optionEquivLeft_X_some]
    rw [h1, MvPolynomial.aeval_rename, hcomp]
  -- Apply `exists_sign_realizable_iff_sign` for each `σ : Fin m → SignType`.
  have hreal : ∀ σ : Fin m → SignType,
      ∃ (ι : Type) (_ : Fintype ι) (G : ι → MvPolynomial (α ⊕ Fin n) ℤ)
        (Ψ : (ι → SignType) → Prop),
        ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
          (w : α ⊕ Fin n → R),
          (∃ t : R, ∀ j : Fin m,
              SignType.sign (((Q j).map (MvPolynomial.aeval w).toRingHom).eval t) = σ j) ↔
            Ψ (fun i => SignType.sign (MvPolynomial.aeval w (G i))) :=
    fun σ => exists_sign_realizable_iff_sign.{u, _} Q σ
  choose ι instι G Ψ hΨ using hreal
  -- Combine all `σ : Fin m → SignType` into one finite sign condition on `Σ σ, ι σ`.
  let Ptot : (Σ σ : Fin m → SignType, ι σ) → MvPolynomial (α ⊕ Fin n) ℤ := fun x => G x.1 x.2
  let Φtot : ((Σ σ : Fin m → SignType, ι σ) → SignType) → Prop :=
    fun s => ∃ σ : Fin m → SignType, Φ σ ∧ Ψ σ (fun i => s ⟨σ, i⟩)
  obtain ⟨ψ, hψ_qf, hψ_iff⟩ :=
    BoundedFormula.exists_isQF_realize_iff_sign.{u, _, _} Ptot Φtot
  refine ⟨ψ, hψ_qf, fun R _ _ _ _ _ _ _ v xs => ?_⟩
  rw [BoundedFormula.realize_ex, hψ_iff R v xs]
  constructor
  · rintro ⟨t, ht⟩
    rw [hp R v (Fin.snoc xs t)] at ht
    let σ : Fin m → SignType := fun j =>
      SignType.sign (MvPolynomial.aeval (Sum.elim v (Fin.snoc xs t)) (p j))
    refine ⟨σ, ht, (hΨ σ R (Sum.elim v xs)).mp ⟨t, fun j => ?_⟩⟩
    rw [hQeval R v xs t j]
  · rintro ⟨σ, hΦσ, hΨσ⟩
    obtain ⟨t, ht⟩ := (hΨ σ R (Sum.elim v xs)).mpr hΨσ
    refine ⟨t, (hp R v (Fin.snoc xs t)).mpr ?_⟩
    have hfun : (fun j => SignType.sign (MvPolynomial.aeval (Sum.elim v (Fin.snoc xs t)) (p j))) =
        σ := funext fun j => by rw [← hQeval R v xs t j, ht j]
    rwa [hfun]

/-- **Tarski's Uniform Quantifier Elimination for Real Closed Fields** (`main.tex:141-152`):
every first-order formula `φ` in the language of ordered rings `L_or` is equivalent, uniformly
across all ordered real closed fields `R` in universe `u`, to a quantifier-free `L_or`-formula
`ψ`. -/
theorem exists_isQF_realize_iff_of_isRealClosed {α : Type*} {n : ℕ}
    (φ : L_or.BoundedFormula α n) :
    ∃ ψ : L_or.BoundedFormula α n, ψ.IsQF ∧
      ∀ (R : Type u) [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
        [LinearOrder R] [IsStrictOrderedRing R] [L_or.OrderedStructure R] [IsRealClosed R]
        (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ ψ.Realize v xs := by
  induction φ with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    exact ⟨t₁.bdEqual t₂, (BoundedFormula.IsAtomic.equal t₁ t₂).isQF,
      fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | rel r ts =>
    exact ⟨r.boundedFormula ts, (BoundedFormula.IsAtomic.rel r ts).isQF,
      fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, hq₁, h₁⟩ := ih₁
    obtain ⟨ψ₂, hq₂, h₂⟩ := ih₂
    exact ⟨ψ₁ ⟹ ψ₂, hq₁.imp hq₂, fun R _ _ _ _ _ _ _ v xs => by
      simp only [BoundedFormula.realize_imp, h₁ R v xs, h₂ R v xs]⟩
  | all φ ih =>
    obtain ⟨ψ, hq, h⟩ := ih
    obtain ⟨χ, hχ_qf, hχ⟩ := exists_isQF_realize_ex_iff_of_isRealClosed.{u, _} hq.not
    refine ⟨∼χ, hχ_qf.not, fun R _ _ _ _ _ _ _ v xs => ?_⟩
    rw [BoundedFormula.realize_not, ← hχ R v xs, BoundedFormula.realize_ex,
      BoundedFormula.realize_all]
    simp only [BoundedFormula.realize_not, not_exists, not_not, h R v]

/-- Quantifier-free sentences of `L_or` have the same truth value in every ordered field (since
constant integer polynomials evaluate to integer casts with field-independent signs). -/
private theorem qf_sentence_realize_iff_of_orderedField
    (R : Type u) (S : Type v)
    [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
    [LinearOrder R] [IsStrictOrderedRing R] [L_or.OrderedStructure R]
    [Field S] [Ring.CompatibleRing S] [Language.order.Structure S]
    [LinearOrder S] [IsStrictOrderedRing S] [L_or.OrderedStructure S]
    {ψ : L_or.Sentence} (hψ : ψ.IsQF) :
    R ⊨ ψ ↔ S ⊨ ψ := by
  suffices h : ∀ {n : ℕ} (χ : L_or.BoundedFormula Empty n) (_ : χ.IsQF) (z : Fin n → ℤ),
      χ.Realize Empty.elim (fun i => (z i : R)) ↔ χ.Realize Empty.elim (fun i => (z i : S)) by
    let z0 : Fin 0 → ℤ := finZeroElim
    have h0 := h ψ hψ z0
    have hR0 : (fun i : Fin 0 => ((z0 i : ℤ) : R)) = default := Subsingleton.elim _ _
    have hS0 : (fun i : Fin 0 => ((z0 i : ℤ) : S)) = default := Subsingleton.elim _ _
    have hE0 : (Empty.elim : Empty → R) = default := Subsingleton.elim _ _
    have hES0 : (Empty.elim : Empty → S) = default := Subsingleton.elim _ _
    simpa only [Sentence.Realize, Formula.Realize, hR0, hS0, hE0, hES0] using h0
  intro n χ hχ
  have hterm : ∀ (t : L_or.Term (Empty ⊕ Fin n)) (z : Fin n → ℤ),
      t.realize (Sum.elim Empty.elim fun i => (z i : R)) =
        ((MvPolynomial.eval (Sum.elim Empty.elim z) t.toMvPolynomial : ℤ) : R) := by
    intro t z
    rw [Term.realize_eq_aeval_toMvPolynomial]
    induction t.toMvPolynomial using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p a ih =>
      rcases a with a | i
      · exact Empty.elim a
      · simp [map_mul, ih]
  have htermS : ∀ (t : L_or.Term (Empty ⊕ Fin n)) (z : Fin n → ℤ),
      t.realize (Sum.elim Empty.elim fun i => (z i : S)) =
        ((MvPolynomial.eval (Sum.elim Empty.elim z) t.toMvPolynomial : ℤ) : S) := by
    intro t z
    rw [Term.realize_eq_aeval_toMvPolynomial]
    induction t.toMvPolynomial using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p a ih =>
      rcases a with a | i
      · exact Empty.elim a
      · simp [map_mul, ih]
  induction hχ with
  | falsum => intro _; exact Iff.rfl
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      intro z
      simp only [BoundedFormula.realize_bdEqual, hterm, htermS, Int.cast_inj]
    | rel r ts =>
      intro z
      rcases r with r | r
      · exact nomatch r
      · rename_i k
        cases r
        change Structure.RelMap (IsOrdered.leSymb : L_or.Relations 2)
            (fun i => (ts i).realize (Sum.elim Empty.elim fun i => (z i : R))) ↔
          Structure.RelMap (IsOrdered.leSymb : L_or.Relations 2)
            (fun i => (ts i).realize (Sum.elim Empty.elim fun i => (z i : S)))
        rw [relMap_leSymb (L := L_or), relMap_leSymb (L := L_or)]
        simp only [hterm, htermS, Int.cast_le]
  | imp _ _ ih₁ ih₂ =>
    intro z
    simp only [BoundedFormula.realize_imp, ih₁ z, ih₂ z]

@[instance_reducible]
private def uliftLinearOrder (R : Type u) [LinearOrder R] : LinearOrder (ULift.{v} R) :=
  LinearOrder.lift' ULift.down ULift.down_injective

private theorem uliftIsStrictOrderedRing (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let _ := uliftLinearOrder.{u, v} R
    IsStrictOrderedRing (ULift.{v} R) := by
  let _ := uliftLinearOrder.{u, v} R
  have _ : IsOrderedAddMonoid (ULift.{v} R) :=
    { add_le_add_left := fun _ _ hab c => add_le_add_left (α := R) hab c.down }
  have _ : ZeroLEOneClass (ULift.{v} R) := ⟨(zero_le_one : (0 : R) ≤ 1)⟩
  exact IsStrictOrderedRing.of_mul_pos fun _ _ ha hb => mul_pos (α := R) ha hb

private theorem uliftIsRealClosed (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] :
    let _ := uliftLinearOrder.{u, v} R
    let _ := uliftIsStrictOrderedRing.{u, v} R
    IsRealClosed (ULift.{v} R) := by
  let _ := uliftLinearOrder.{u, v} R
  have _ : IsStrictOrderedRing (ULift.{v} R) := uliftIsStrictOrderedRing.{u, v} R
  refine IsRealClosed.of_linearOrderedField (fun {a} ha => ?_) (fun {p} hp => ?_)
  · obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp (show (0 : R) ≤ a.down from ha)
    exact ⟨ULift.up y, by ext; simpa [sq] using hy⟩
  · let p' : R[X] := p.map ULift.ringEquiv.toRingHom
    have hp' : Odd p'.natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective ULift.ringEquiv.injective]
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hp'
    refine ⟨ULift.up r, ?_⟩
    rw [Polynomial.IsRoot]
    apply ULift.ringEquiv.injective
    rw [map_zero]
    have hev : ULift.ringEquiv (p.eval (ULift.up r)) = p'.eval r := by
      simp only [p', Polynomial.eval_map]
      exact Polynomial.hom_eval₂ p (RingHom.id _) ULift.ringEquiv.toRingHom (ULift.up r)
    rw [hev]
    exact hr

private theorem ulift_elementarilyEquivalent
    (R : Type u) [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
    [LinearOrder R] [L_or.OrderedStructure R] :
    let _ := uliftLinearOrder.{u, v} R
    let _ := Ring.compatibleRingOfRing (ULift.{v} R)
    let _ := Language.orderStructure (ULift.{v} R)
    R ≅[L_or] ULift.{v} R := by
  let _ := uliftLinearOrder.{u, v} R
  let _ := Ring.compatibleRingOfRing (ULift.{v} R)
  let _ := Language.orderStructure (ULift.{v} R)
  let e : R ≃[L_or] ULift.{v} R :=
    { toEquiv := Equiv.ulift.symm
      map_fun' := fun {k} f x => by
        rcases f with f | f
        · cases f with
          | add =>
            change ULift.up (Structure.funMap (L := Language.ring) Ring.addFunc x) =
              Structure.funMap (L := Language.ring) Ring.addFunc (ULift.up ∘ x)
            rw [Ring.CompatibleRing.funMap_add, Ring.CompatibleRing.funMap_add]; rfl
          | mul =>
            change ULift.up (Structure.funMap (L := Language.ring) Ring.mulFunc x) =
              Structure.funMap (L := Language.ring) Ring.mulFunc (ULift.up ∘ x)
            rw [Ring.CompatibleRing.funMap_mul, Ring.CompatibleRing.funMap_mul]; rfl
          | neg =>
            change ULift.up (Structure.funMap (L := Language.ring) Ring.negFunc x) =
              Structure.funMap (L := Language.ring) Ring.negFunc (ULift.up ∘ x)
            rw [Ring.CompatibleRing.funMap_neg, Ring.CompatibleRing.funMap_neg]; rfl
          | zero =>
            change ULift.up (Structure.funMap (L := Language.ring) Ring.zeroFunc x) =
              Structure.funMap (L := Language.ring) Ring.zeroFunc (ULift.up ∘ x)
            rw [Ring.CompatibleRing.funMap_zero, Ring.CompatibleRing.funMap_zero]; rfl
          | one =>
            change ULift.up (Structure.funMap (L := Language.ring) Ring.oneFunc x) =
              Structure.funMap (L := Language.ring) Ring.oneFunc (ULift.up ∘ x)
            rw [Ring.CompatibleRing.funMap_one, Ring.CompatibleRing.funMap_one]; rfl
        · exact isEmptyElim f
      map_rel' := fun {k} r x => by
        change Structure.RelMap r (ULift.up ∘ x) ↔ Structure.RelMap r x
        rcases r with r | r
        · exact nomatch r
        · cases r
          exact (relMap_leSymb (L := L_or) (ULift.up ∘ x)).trans
            (relMap_leSymb (L := L_or) x).symm }
  exact StrongHomClass.elementarilyEquivalent e

/-- **Tarski's Completeness / Elementary Equivalence of Real Closed Fields** (`main.tex:134,257`):
any two ordered real closed fields (even in different universes) satisfy the exact same
first-order sentences in the language of ordered rings `L_or`. -/
theorem isRealClosed_elementarilyEquivalent
    (R : Type u) (S : Type v)
    [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
    [LinearOrder R] [IsStrictOrderedRing R] [L_or.OrderedStructure R] [IsRealClosed R]
    [Field S] [Ring.CompatibleRing S] [Language.order.Structure S]
    [LinearOrder S] [IsStrictOrderedRing S] [L_or.OrderedStructure S] [IsRealClosed S] :
    R ≅[L_or] S := by
  rw [FirstOrder.Language.elementarilyEquivalent_iff]
  intro φ
  obtain ⟨ψ, hψ_qf, hψ⟩ := exists_isQF_realize_iff_of_isRealClosed.{max u v, _} φ
  let _ := uliftLinearOrder.{u, v} R
  let _ := uliftLinearOrder.{v, u} S
  have _ : IsStrictOrderedRing (ULift.{v} R) := uliftIsStrictOrderedRing.{u, v} R
  have _ : IsStrictOrderedRing (ULift.{u} S) := uliftIsStrictOrderedRing.{v, u} S
  have _ : IsRealClosed (ULift.{v} R) := uliftIsRealClosed.{u, v} R
  have _ : IsRealClosed (ULift.{u} S) := uliftIsRealClosed.{v, u} S
  let _ := Ring.compatibleRingOfRing (ULift.{v} R)
  let _ := Language.orderStructure (ULift.{v} R)
  let _ := Ring.compatibleRingOfRing (ULift.{u} S)
  let _ := Language.orderStructure (ULift.{u} S)
  have h1 : (R ⊨ φ) ↔ (ULift.{v} R ⊨ φ) :=
    (FirstOrder.Language.elementarilyEquivalent_iff.mp (ulift_elementarilyEquivalent.{u, v} R)) φ
  have h2 : (S ⊨ φ) ↔ (ULift.{u} S ⊨ φ) :=
    (FirstOrder.Language.elementarilyEquivalent_iff.mp (ulift_elementarilyEquivalent.{v, u} S)) φ
  rw [h1, h2]
  have hRφ : (ULift.{v} R ⊨ φ) ↔ (ULift.{v} R ⊨ ψ) := hψ (ULift.{v} R) default default
  have hSφ : (ULift.{u} S ⊨ φ) ↔ (ULift.{u} S ⊨ ψ) := hψ (ULift.{u} S) default default
  rw [hRφ, hSφ]
  exact qf_sentence_realize_iff_of_orderedField (ULift.{v} R) (ULift.{u} S) hψ_qf

/-- Every ordered real closed field satisfies the exact same `L_or`-sentences as `ℝ`. -/
theorem realize_sentence_iff_real (R : Type u)
    [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
    [LinearOrder R] [IsStrictOrderedRing R] [L_or.OrderedStructure R] [IsRealClosed R]
    (φ : L_or.Sentence) :
    (R ⊨ φ) ↔
      let _ := Ring.compatibleRingOfRing ℝ
      let _ := Language.orderStructure ℝ
      (ℝ ⊨ φ) := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  exact (FirstOrder.Language.elementarilyEquivalent_iff.mp
    (isRealClosed_elementarilyEquivalent R ℝ)) φ

end UniformQE

section RCFTheory

/-- The `L_or`-term representing `x ^ k` for `t : L_or.Term α`. -/
private def lorPow {α : Type*} (t : L_or.Term α) : ℕ → L_or.Term α
  | 0 => Term.func (Sum.inl Ring.oneFunc) ![]
  | k + 1 => Term.func (Sum.inl Ring.mulFunc) ![lorPow t k, t]

private theorem realize_lorPow {R α : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (t : L_or.Term α) (k : ℕ) (v : α → R) :
    (lorPow t k).realize v = (t.realize v) ^ k := by
  induction k with
  | zero =>
    simp [lorPow, Term.realize_eq_aeval_toMvPolynomial]
  | succ k ih =>
    rw [lorPow, Term.realize_eq_aeval_toMvPolynomial, Term.toMvPolynomial_func_mul, map_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← Term.realize_eq_aeval_toMvPolynomial, ← Term.realize_eq_aeval_toMvPolynomial, ih, pow_succ]

/-- Auxiliary builder for `x^(2n+1) + ∑_{r < k} a_r x^r` in `2n + 2` bound variables. -/
private def oddMonicPolyGo (n : ℕ) : (k : ℕ) → k ≤ 2 * n + 1 → L_or.Term (Empty ⊕ Fin (2 * n + 2))
  | 0, _ => lorPow (Term.var (Sum.inr ⟨2 * n + 1, by omega⟩)) (2 * n + 1)
  | k + 1, hk =>
    let x : L_or.Term (Empty ⊕ Fin (2 * n + 2)) := Term.var (Sum.inr ⟨2 * n + 1, by omega⟩)
    let coeffVar : L_or.Term (Empty ⊕ Fin (2 * n + 2)) := Term.var (Sum.inr ⟨k, by omega⟩)
    Term.func (Sum.inl Ring.addFunc)
      ![oddMonicPolyGo n k (by omega), Term.func (Sum.inl Ring.mulFunc) ![coeffVar, lorPow x k] ]

/-- The `L_or`-term `x^(2n+1) + a_{2n} x^(2n) + ... + a_0` in `2n + 2` bound variables, where
variable `2n + 1` is `x` and variables `0, ..., 2n` are the coefficients `a_0, ..., a_{2n}`. -/
private def oddMonicPolyTerm (n : ℕ) : L_or.Term (Empty ⊕ Fin (2 * n + 2)) :=
  oddMonicPolyGo n (2 * n + 1) le_rfl

private theorem realize_oddMonicPolyTerm {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (n : ℕ) (v : Empty → R) (xs : Fin (2 * n + 2) → R) :
    (oddMonicPolyTerm n).realize (Sum.elim v xs) =
      (xs ⟨2 * n + 1, by omega⟩) ^ (2 * n + 1) +
        ∑ k : Fin (2 * n + 1), xs ⟨k.1, by omega⟩ * (xs ⟨2 * n + 1, by omega⟩) ^ k.1 := by
  unfold oddMonicPolyTerm
  suffices h : ∀ (k : ℕ) (hk : k ≤ 2 * n + 1),
      (oddMonicPolyGo n k hk).realize (Sum.elim v xs) =
        (xs ⟨2 * n + 1, by omega⟩) ^ (2 * n + 1) +
          ∑ r ∈ Finset.range k,
            if hr : r < 2 * n + 1 then xs ⟨r, by omega⟩ * (xs ⟨2 * n + 1, by omega⟩) ^ r
            else 0 by
    rw [h (2 * n + 1) le_rfl]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.2]
  intro k hk
  induction k with
  | zero =>
    simp [oddMonicPolyGo, realize_lorPow]
  | succ k ih =>
    rw [oddMonicPolyGo, Term.realize_eq_aeval_toMvPolynomial, Term.toMvPolynomial_func_add,
      map_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      Term.toMvPolynomial_func_mul, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, ← Term.realize_eq_aeval_toMvPolynomial,
      ← Term.realize_eq_aeval_toMvPolynomial, ← Term.realize_eq_aeval_toMvPolynomial,
      ih (by omega), realize_lorPow, Finset.sum_range_succ]
    have hlt : k < 2 * n + 1 := by omega
    simp only [hlt, ↓reduceDIte, Term.realize_var, Sum.elim_inr]
    ring

/-- The `L_or`-sentence asserting that every monic polynomial of degree `2n + 1` has a root. -/
def oddDegreeRootSentence (n : ℕ) : L_or.Sentence :=
  BoundedFormula.alls
    ((oddMonicPolyTerm n).bdEqual (Term.func (Sum.inl Ring.zeroFunc) ![])).ex

private theorem realize_oddDegreeRootSentence_iff {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] (n : ℕ) :
    (R ⊨ oddDegreeRootSentence n) ↔
      ∀ cs : Fin (2 * n + 1) → R, ∃ r : R,
        r ^ (2 * n + 1) + ∑ k : Fin (2 * n + 1), cs k * r ^ k.1 = 0 := by
  rw [Sentence.Realize, oddDegreeRootSentence, BoundedFormula.realize_alls]
  refine forall_congr' fun cs => ?_
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun r => ?_
  rw [BoundedFormula.realize_bdEqual, realize_oddMonicPolyTerm]
  have h0 : (Term.func (Sum.inl Ring.zeroFunc) ![] :
      L_or.Term (Empty ⊕ Fin (2 * n + 2))).realize (Sum.elim default (Fin.snoc cs r)) = 0 := by
    simp [Term.realize_eq_aeval_toMvPolynomial]
  have hsnoc_last :
      Fin.snoc (α := fun _ => R) cs r ⟨2 * n + 1, by omega⟩ = r :=
    Fin.snoc_last (α := fun _ => R) r cs
  have hsnoc_lt : ∀ k : Fin (2 * n + 1),
      Fin.snoc (α := fun _ => R) cs r ⟨k.1, by omega⟩ = cs k := fun k =>
    Fin.snoc_castSucc (α := fun _ => R) r cs k
  simp only [h0, hsnoc_last, hsnoc_lt]

/-- The `L_or`-sentence asserting `∀ x y z, x ≤ y → x + z ≤ y + z`. -/
@[expose] def addLeAddSentence : L_or.Sentence :=
  ∀' ∀' ∀' (Term.le (&0) (&1) ⟹
    Term.le (Term.func (Sum.inl Ring.addFunc) ![&0, &2])
            (Term.func (Sum.inl Ring.addFunc) ![&1, &2]))

/-- The `L_or`-sentence asserting `∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ x * y`. -/
@[expose] def mulNonnegSentence : L_or.Sentence :=
  ∀' ∀' (Term.le (Term.func (Sum.inl Ring.zeroFunc) ![]) (&0) ⟹
    Term.le (Term.func (Sum.inl Ring.zeroFunc) ![]) (&1) ⟹
    Term.le (Term.func (Sum.inl Ring.zeroFunc) ![])
      (Term.func (Sum.inl Ring.mulFunc) ![&0, &1]))

/-- The `L_or`-sentence asserting `∀ x, 0 ≤ x → ∃ y, y * y = x`. -/
@[expose] def nonnegIsSquareSentence : L_or.Sentence :=
  ∀' (Term.le (Term.func (Sum.inl Ring.zeroFunc) ![]) (&0) ⟹
    ∃' ((Term.func (Sum.inl Ring.mulFunc) ![&1, &1]).bdEqual (&0)))

/-- **The first-order theory `RCF` of Real Closed Ordered Fields** in `L_or` (`main.tex:133-134`):
field axioms, linear order axioms, ordered-ring axioms (`add_le_add_right`, `mul_nonneg`),
existence of square roots for nonnegative elements, and existence of roots for all monic
odd-degree polynomials. -/
@[expose] def rcfTheory : L_or.Theory :=
  (LHom.sumInl : Language.ring →ᴸ L_or).onSentence '' Language.Theory.field ∪
  L_or.linearOrderTheory ∪
  {addLeAddSentence, mulNonnegSentence, nonnegIsSquareSentence} ∪
  Set.range oddDegreeRootSentence

private theorem realize_addLeAddSentence_iff {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [L_or.OrderedStructure R] :
    (R ⊨ addLeAddSentence) ↔ ∀ x y z : R, x ≤ y → x + z ≤ y + z := by
  simp only [addLeAddSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, Term.realize_eq_aeval_toMvPolynomial,
    Term.toMvPolynomial_func_add, Term.toMvPolynomial_var, map_add, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Sum.elim_inr]
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
  have h0 : Fin.snoc (α := fun _ => R)
      (Fin.snoc (α := fun _ => R)
        (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x) y) z 0 = x := by
    simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ => R)
      (Fin.snoc (α := fun _ => R)
        (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x) y) z 1 = y := by
    simp [Fin.snoc]
  have h2 : Fin.snoc (α := fun _ => R)
      (Fin.snoc (α := fun _ => R)
        (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x) y) z 2 = z := by
    simp [Fin.snoc]
  rw [h0, h1, h2]

private theorem realize_mulNonnegSentence_iff {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [L_or.OrderedStructure R] :
    (R ⊨ mulNonnegSentence) ↔ ∀ x y : R, 0 ≤ x → 0 ≤ y → 0 ≤ x * y := by
  simp only [mulNonnegSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, Term.realize_eq_aeval_toMvPolynomial,
    Term.toMvPolynomial_func_zero, Term.toMvPolynomial_func_mul, Term.toMvPolynomial_var,
    map_zero, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, Sum.elim_inr]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  have h0 : Fin.snoc (α := fun _ => R)
      (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x) y 0 = x := by
    simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ => R)
      (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x) y 1 = y := by
    simp [Fin.snoc]
  rw [h0, h1]

private theorem realize_nonnegIsSquareSentence_iff {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [L_or.OrderedStructure R] :
    (R ⊨ nonnegIsSquareSentence) ↔ ∀ x : R, 0 ≤ x → ∃ y : R, y * y = x := by
  simp only [nonnegIsSquareSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, Term.realize_le,
    BoundedFormula.realize_bdEqual, Term.realize_eq_aeval_toMvPolynomial,
    Term.toMvPolynomial_func_zero, Term.toMvPolynomial_func_mul, Term.toMvPolynomial_var,
    map_zero, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, Sum.elim_inr]
  refine forall_congr' fun x => ?_
  have hx : Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x 0 = x := by simp [Fin.snoc]
  rw [hx]
  refine imp_congr_right fun _ => exists_congr fun y => ?_
  have h0 : Fin.snoc (α := fun _ => R)
      (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x) y 0 = x := by
    simp [Fin.snoc]
  have h1 : Fin.snoc (α := fun _ => R)
      (Fin.snoc (α := fun _ => R) (default : Fin 0 → R) x) y 1 = y := by
    simp [Fin.snoc]
  rw [h0, h1]

/-- Every ordered real closed field models `rcfTheory`. -/
theorem model_rcfTheory_of_isRealClosed (R : Type u)
    [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
    [LinearOrder R] [IsStrictOrderedRing R] [L_or.OrderedStructure R] [IsRealClosed R] :
    R ⊨ rcfTheory := by
  rw [Theory.model_iff]
  intro φ hφ
  rcases hφ with ((⟨ψ, hψ, rfl⟩ | hψ) | (rfl | rfl | rfl)) | ⟨n, rfl⟩
  · rw [LHom.realize_onSentence]
    exact Theory.realize_sentence_of_mem Language.Theory.field hψ
  · exact @Theory.realize_sentence_of_mem L_or R _ L_or.linearOrderTheory _ _ hψ
  · exact realize_addLeAddSentence_iff.mpr fun x y z hxy => add_le_add_left hxy z
  · exact realize_mulNonnegSentence_iff.mpr fun x y hx hy => mul_nonneg hx hy
  · refine realize_nonnegIsSquareSentence_iff.mpr fun x hx => ?_
    obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp hx
    exact ⟨y, hy.symm⟩
  · refine (realize_oddDegreeRootSentence_iff n).mpr fun cs => ?_
    let p : R[X] := Polynomial.X ^ (2 * n + 1) +
      ∑ k : Fin (2 * n + 1), Polynomial.C (cs k) * Polynomial.X ^ k.1
    have hdeg_le : (∑ k : Fin (2 * n + 1), Polynomial.C (cs k) * Polynomial.X ^ k.1).natDegree ≤
        2 * n :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
        Nat.le_of_lt_succ (lt_of_le_of_lt
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)) k.2)
    have hdeg_lt : (∑ k : Fin (2 * n + 1), Polynomial.C (cs k) * Polynomial.X ^ k.1).natDegree <
        2 * n + 1 := by omega
    have hp_deg : p.natDegree = 2 * n + 1 := by
      dsimp only [p]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeg_lt),
        Polynomial.natDegree_X_pow]
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p)
      (by rw [hp_deg]; exact ⟨n, rfl⟩)
    refine ⟨r, ?_⟩
    have hsum : (∑ k : Fin (2 * n + 1), Polynomial.C (cs k) * Polynomial.X ^ k.1).eval r =
        ∑ k : Fin (2 * n + 1), cs k * r ^ k.1 := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp
    simpa [p, Polynomial.IsRoot, hsum] using hr

/-- Every `L_or`-model of `rcfTheory` is elementarily equivalent to `ℝ`. -/
theorem model_rcfTheory_elementarilyEquivalent_real (M : Type u) [instM : L_or.Structure M]
    [hM : M ⊨ rcfTheory] :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    M ≅[L_or] ℝ := by
  classical
  -- Extract the ring and order reduct structures from `L_or.Structure M`.
  let instRing : Language.ring.Structure M := (LHom.sumInl : Language.ring →ᴸ L_or).reduct M
  let instOrd : Language.order.Structure M := (LHom.sumInr : Language.order →ᴸ L_or).reduct M
  have hsum : instM = Language.ring.sumStructure Language.order M := by
    cases instM with
    | mk f r =>
      change Language.Structure.mk f r = Language.Structure.mk _ _
      congr 1
      · funext k s x; cases s <;> rfl
      · funext k s x; cases s <;> rfl
  have hM_field : M ⊨ Language.Theory.field := by
    rw [Theory.model_iff]
    intro φ hφ
    have hmem : (LHom.sumInl : Language.ring →ᴸ L_or).onSentence φ ∈ rcfTheory :=
      Or.inl (Or.inl (Or.inl ⟨φ, hφ, rfl⟩))
    exact (LHom.realize_onSentence M (LHom.sumInl : Language.ring →ᴸ L_or) φ).mp
      (Theory.realize_sentence_of_mem rcfTheory hmem)
  have hM_ord : M ⊨ L_or.linearOrderTheory := by
    rw [Theory.model_iff]
    intro φ hφ
    exact Theory.realize_sentence_of_mem rcfTheory (Or.inl (Or.inl (Or.inr hφ)))
  let _ : Field M := FirstOrder.Field.fieldOfModelField M
  let _ : Ring.CompatibleRing M := FirstOrder.Field.compatibleRingOfModelField M
  let _ : LinearOrder M := L_or.linearOrderOfModels M
  have hOrdM : L_or.OrderedStructure M :=
    ⟨fun x => by
      have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
      rw [hx]; exact Iff.rfl⟩
  have hadd : ∀ x y z : M, x ≤ y → x + z ≤ y + z := by
    have h := Theory.realize_sentence_of_mem (L := L_or) (M := M) rcfTheory
      (show addLeAddSentence ∈ rcfTheory from Or.inl (Or.inr (Or.inl rfl)))
    rw [hsum] at h hOrdM
    exact realize_addLeAddSentence_iff.mp h
  have hmul : ∀ x y : M, 0 ≤ x → 0 ≤ y → 0 ≤ x * y := by
    have h := Theory.realize_sentence_of_mem (L := L_or) (M := M) rcfTheory
      (show mulNonnegSentence ∈ rcfTheory from Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    rw [hsum] at h hOrdM
    exact realize_mulNonnegSentence_iff.mp h
  have hsq : ∀ x : M, 0 ≤ x → IsSquare x := by
    have h := Theory.realize_sentence_of_mem (L := L_or) (M := M) rcfTheory
      (show nonnegIsSquareSentence ∈ rcfTheory from Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    rw [hsum] at h hOrdM
    intro x hx
    obtain ⟨y, hy⟩ := realize_nonnegIsSquareSentence_iff.mp h x hx
    exact ⟨y, hy.symm⟩
  have _ : IsOrderedAddMonoid M :=
    { add_le_add_left := fun a b hab c => by simpa [add_comm] using hadd a b c hab }
  have _ : ZeroLEOneClass M := ⟨by
    rcases le_total (0 : M) 1 with h | h
    · exact h
    · have hneg : (0 : M) ≤ -1 := by simpa using hadd 1 0 (-1) h
      have := hmul (-1) (-1) hneg hneg
      simpa using this⟩
  have _ : IsStrictOrderedRing M := by
    refine IsStrictOrderedRing.of_mul_pos fun a b ha hb => ?_
    have hnn : 0 ≤ a * b := hmul a b ha.le hb.le
    exact lt_of_le_of_ne hnn (mul_ne_zero ha.ne' hb.ne').symm
  have hodd : ∀ p : M[X], Odd p.natDegree → ∃ x : M, p.IsRoot x := by
    intro p ⟨n, hn⟩
    have hp_ne : p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hn
      omega
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    let q : M[X] := Polynomial.C p.leadingCoeff⁻¹ * p
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]
    have hq_deg : q.natDegree = 2 * n + 1 := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc), hn]
    have hax := @Theory.realize_sentence_of_mem L_or M instM rcfTheory _ _
      (show oddDegreeRootSentence n ∈ rcfTheory from Or.inr ⟨n, rfl⟩)
    rw [hsum] at hax
    obtain ⟨r, hr⟩ :=
      (realize_oddDegreeRootSentence_iff n).mp hax (fun k : Fin (2 * n + 1) => q.coeff k.1)
    have hlead : q.coeff (2 * n + 1) = 1 := by
      rw [← hq_deg]
      exact hq_monic.leadingCoeff
    have hq_eval : q.eval r = 0 := by
      rw [Polynomial.eval_eq_sum_range, hq_deg, Finset.sum_range_succ, hlead, one_mul, add_comm,
        ← Fin.sum_univ_eq_sum_range]
      exact hr
    refine ⟨r, ?_⟩
    rw [Polynomial.IsRoot]
    have h0' : p.leadingCoeff⁻¹ * p.eval r = 0 := by simpa [q] using hq_eval
    exact (mul_eq_zero.mp h0').resolve_left (inv_ne_zero hlc)
  have _ : IsRealClosed M := IsRealClosed.of_linearOrderedField (fun {a} ha => hsq a ha)
    (fun {p} hp => hodd p hp)
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hOrdSum : @L_or.OrderedStructure M _ _ (Language.ring.sumStructure Language.order M) := by
    rwa [← hsum]
  rw [FirstOrder.Language.elementarilyEquivalent_iff]
  intro φ
  have heq : @Sentence.Realize L_or M (Language.ring.sumStructure Language.order M) φ ↔
      (ℝ ⊨ φ) :=
    (@FirstOrder.Language.elementarilyEquivalent_iff L_or M ℝ
      (Language.ring.sumStructure Language.order M) _).mp
      (@isRealClosed_elementarilyEquivalent M ℝ _ _ _ _ _ hOrdSum _ _ _ _ _ _ _ _) φ
  change @Sentence.Realize L_or M instM φ ↔ _
  rw [hsum]
  exact heq

/-- **Tarski's Completeness Theorem for RCF** (`main.tex:134`): `rcfTheory` is a complete
first-order theory in the language of ordered rings. -/
theorem rcfTheory_isComplete : rcfTheory.IsComplete := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hR : ℝ ⊨ rcfTheory := model_rcfTheory_of_isRealClosed ℝ
  refine ⟨⟨Theory.ModelType.of rcfTheory ℝ⟩, fun φ => ?_⟩
  by_cases hφ : ℝ ⊨ φ
  · left
    rw [Theory.models_sentence_iff]
    intro M
    exact ((FirstOrder.Language.elementarilyEquivalent_iff.mp
      (model_rcfTheory_elementarilyEquivalent_real M)) φ).mpr hφ
  · right
    rw [Theory.models_sentence_iff]
    intro M
    rw [Sentence.realize_not]
    intro hMφ
    exact hφ (((FirstOrder.Language.elementarilyEquivalent_iff.mp
      (model_rcfTheory_elementarilyEquivalent_real M)) φ).mp hMφ)

/-- An `L_or`-sentence is a logical consequence of `rcfTheory` iff it holds in `ℝ`
(`main.tex:134`). -/
theorem rcfTheory_models_iff_real (φ : L_or.Sentence) :
    (rcfTheory ⊨ᵇ φ) ↔
      let _ := Ring.compatibleRingOfRing ℝ
      let _ := Language.orderStructure ℝ
      (ℝ ⊨ φ) := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hR : ℝ ⊨ rcfTheory := model_rcfTheory_of_isRealClosed ℝ
  constructor
  · intro h
    exact (Theory.models_sentence_iff.mp h) (Theory.ModelType.of rcfTheory ℝ)
  · intro hφ
    rw [Theory.models_sentence_iff]
    intro M
    exact ((FirstOrder.Language.elementarilyEquivalent_iff.mp
      (model_rcfTheory_elementarilyEquivalent_real M)) φ).mpr hφ

end RCFTheory

section PaperExamples

/-- Verification of the introductory FOL example `eqn:exampleintro` (`main.tex:73-76`):
`(∀ y) (∃ x) x^2 = y` holds in `ℂ` and `ℝ_{>0}`, and fails in `ℝ`, `ℕ`, and `ℚ`. -/
theorem exampleIntro_semantics :
    (∀ y : ℂ, ∃ x : ℂ, x ^ 2 = y) ∧
    (∀ y : {r : ℝ // 0 < r}, ∃ x : {r : ℝ // 0 < r}, x.1 ^ 2 = y.1) ∧
    ¬ (∀ y : ℝ, ∃ x : ℝ, x ^ 2 = y) ∧
    ¬ (∀ y : ℕ, ∃ x : ℕ, x ^ 2 = y) ∧
    ¬ (∀ y : ℚ, ∃ x : ℚ, x ^ 2 = y) := by
  refine ⟨fun y => ?_,
    fun y => ⟨⟨Real.sqrt y.1, Real.sqrt_pos.mpr y.2⟩, Real.sq_sqrt y.2.le⟩,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · let r : ℝ := Real.sqrt (y.re ^ 2 + y.im ^ 2)
    have hr_sq : r ^ 2 = y.re ^ 2 + y.im ^ 2 := Real.sq_sqrt (by positivity)
    have hr_ge : |y.re| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y.im])
    have h1 : 0 ≤ (r + y.re) / 2 := by linarith [neg_abs_le y.re, hr_ge]
    have h2 : 0 ≤ (r - y.re) / 2 := by linarith [le_abs_self y.re, hr_ge]
    let u : ℝ := Real.sqrt ((r + y.re) / 2)
    let v : ℝ := Real.sqrt ((r - y.re) / 2)
    have hu2 : u ^ 2 = (r + y.re) / 2 := Real.sq_sqrt h1
    have hv2 : v ^ 2 = (r - y.re) / 2 := Real.sq_sqrt h2
    have huv2 : (2 * u * v) ^ 2 = y.im ^ 2 := by
      calc
        (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
        _ = 4 * ((r + y.re) / 2) * ((r - y.re) / 2) := by rw [hu2, hv2]
        _ = r ^ 2 - y.re ^ 2 := by ring
        _ = y.im ^ 2 := by linarith
    have huv_nonneg : 0 ≤ 2 * u * v := by positivity
    by_cases him : 0 ≤ y.im
    · refine ⟨⟨u, v⟩, ?_⟩
      apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im]
      · nlinarith
      · have h2uv : 2 * u * v = y.im := by nlinarith
        linarith
    · refine ⟨⟨u, -v⟩, ?_⟩
      apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im]
      · nlinarith
      · have h2uv : 2 * u * v = -y.im := by nlinarith
        linarith
  · obtain ⟨x, hx⟩ := h (-1)
    nlinarith [sq_nonneg x]
  · obtain ⟨x, hx⟩ := h 2
    have h1 : x ≤ 1 ∨ 2 ≤ x := by omega
    rcases h1 with h1 | h1 <;> nlinarith
  · obtain ⟨x, hx⟩ := h (-1)
    nlinarith [sq_nonneg x]

/-- Verification of the quantifier-elimination example `eqn:example` (`main.tex:124-126,145-150`):
over any ordered real closed field (indeed any ordered field!),
`(∀ x) a * x^2 + b * x + c > 0` is equivalent to the paper's 3-disjunct quantifier-free formula. -/
theorem exampleQuadratic_qe_iff {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) :
    (∀ x : R, 0 < a * x ^ 2 + b * x + c) ↔
      (a = 0 ∧ b = 0 ∧ 0 < c) ∨
      (0 ≤ a ∧ b = 0 ∧ 0 < c ∧ b ^ 2 < 4 * a * c) ∨
      (0 < a ∧ b ^ 2 < 4 * a * c) := by
  constructor
  · intro h
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exfalso
      let M : R := (|b| + |c| + 1) / (-a) + 1
      have hMdef : M = (|b| + |c| + 1) / (-a) + 1 := rfl
      have hna : 0 < -a := neg_pos.mpr ha
      have hM1 : 1 < M := by
        have hpos : 0 < (|b| + |c| + 1) / (-a) :=
          div_pos (by linarith [abs_nonneg b, abs_nonneg c]) hna
        linarith
      have hMge : (|b| + |c| + 1) / (-a) < M := by linarith
      have hmul : |b| + |c| + 1 < (-a) * M := by
        rwa [div_lt_iff₀ hna, mul_comm] at hMge
      have hval := h M
      have hbM : b * M ≤ |b| * M := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
      have hc : c ≤ |c| := le_abs_self c
      nlinarith [abs_nonneg b, abs_nonneg c]
    · left
      have hc : 0 < c := by simpa using h 0
      refine ⟨rfl, ?_, hc⟩
      by_contra hb
      have hval := h (-c / b)
      have : b * (-c / b) + c = 0 := by
        rw [mul_div_cancel₀ _ hb]
        ring
      linarith
    · right; right
      refine ⟨ha, ?_⟩
      have hval := h (-b / (2 * a))
      have h2a : 0 < 2 * a := by linarith
      have h4a : 0 < 4 * a := by linarith
      have hcomp : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) =
          4 * a * c - b ^ 2 := by
        have ha0 : a ≠ 0 := ha.ne'
        field_simp [ha0]
        ring
      have hpos : 0 < 4 * a * c - b ^ 2 := by
        rw [← hcomp]
        exact mul_pos h4a hval
      linarith
  · rintro (⟨rfl, rfl, hc⟩ | ⟨_, rfl, hc, hdisc⟩ | ⟨ha, hdisc⟩) x
    · simpa using hc
    · have ha : 0 < a := by nlinarith
      nlinarith [sq_nonneg x]
    · have h4a : 0 < 4 * a := by linarith
      have hsq : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) := by
        ring
      have hpos : 0 < 4 * a * (a * x ^ 2 + b * x + c) := by
        rw [hsq]
        nlinarith [sq_nonneg (2 * a * x + b)]
      exact pos_of_mul_pos_right hpos h4a.le

end PaperExamples

end Papers.arxiv_2309_12399
