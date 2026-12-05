module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On difference equations
   with `$B$'-type solitons on three dimensional lattice", arXiv:2303.17726 (v1),
   https://arxiv.org/abs/2303.17726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.LinearAlgebra.Determinant.Pfaffian

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Theta Functions and Scattering Phases for AKP, BKP, and KdV Solitons

Formalization of Section 3 and the coupling parametrization of Section 4 of Sergey M. Sergeev,
*"On difference equations with `$B$'-type solitons on three dimensional lattice"*
(`arXiv:2303.17726v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `cayleyE`, `solitonShiftOmega`, `akpPhase`, `bkpPhase`, `kdvPhase`, `couplingEta`: cross-ratios,
  shift exponents, scattering phases, and couplings.
* `AKPMode`, `thetaA`, `thetaAFin`, `thetaAFin_eq_sum_powerset`, `thetaAFin_eq_det`: general
  `g`-soliton AKP rational `Θ`-function and Cauchy determinant representation.
* `BKPMode`, `tauB`, `tauBFin`, `tauBFin_eq_sum_powerset`, `tauBFin_eq_pfaffian`: general
  `g`-soliton BKP rational `τ`-function and Pfaffian representation.
* `KDVMode`, `thetaKDV`, `thetaKDVFin`, `thetaKDV_eq_thetaA`, `shiftAKPModes`, `shiftBKPModes`,
  `shiftKDVModes`: KdV specialization and discrete lattice mode shifts.

## Source correspondence

* `\label{E}`, `\label{exps}`, `\label{A-phase}`, `\label{shifts}`, `\label{KDV}`,
  `\label{etas}` (`main.tex:200-335`): `cayleyE`, `solitonShiftOmega`, `akpPhase`, `bkpPhase`,
  `kdvPhase`, `thetaA`, `tauB`, `thetaKDV`, `shift*`, `couplingEta`.

## Formalization notes

* In Eq. (3.3) (`main.tex:210`), `S_A` prints `(x - x')(y - x')` in the numerator instead of
  `(x - x')(y - y')`; `akpPhase` uses the standard factor `(y - y')`.
-/

public section

namespace Papers.arxiv_2303_17726

/-! ### 1. Cayley cross-ratio, scattering phases, shift exponents, and couplings -/

section Phases

variable {K : Type*} [Field K]

/-- The Cayley cross-ratio `E(x, y) = (x - y) / (x + y)`. -/
def cayleyE (x y : K) : K := (x - y) / (x + y)
theorem cayleyE_def (x y : K) : cayleyE x y = (x - y) / (x + y) := by delta cayleyE; rfl
@[simp] theorem cayleyE_self (x : K) : cayleyE x x = 0 := by simp [cayleyE]
theorem cayleyE_swap (x y : K) : cayleyE y x = -cayleyE x y := by
  simp only [cayleyE, add_comm y x, ← neg_sub x y, neg_div]
theorem cayleyE_neg_neg (x y : K) : cayleyE (-x) (-y) = cayleyE x y := by
  simp only [cayleyE]
  rw [show -x - -y = -(x - y) by ring, show -x + -y = -(x + y) by ring, neg_div_neg_eq]
theorem cayleyE_mul_neg_right {x y : K} (hsub : x - y ≠ 0) (hadd : x + y ≠ 0) :
    cayleyE x y * cayleyE x (-y) = 1 := by
  simp only [cayleyE, sub_neg_eq_add, ← sub_eq_add_neg]; field_simp

/-- The lattice shift exponent `ω_k = E(x, p) / E(y, p)`. -/
def solitonShiftOmega (p x y : K) : K := cayleyE x p / cayleyE y p
theorem solitonShiftOmega_def (p x y : K) :
    solitonShiftOmega p x y = cayleyE x p / cayleyE y p := by delta solitonShiftOmega; rfl

/-- Pairing invariance `ω_k(-y, -x) = ω_k(x, y)` under `(x, y) ↦ (-y, -x)`. -/
theorem solitonShiftOmega_pair {p x y : K} (hx_sub : x - p ≠ 0) (hx_add : x + p ≠ 0)
    (hy_sub : y - p ≠ 0) (hy_add : y + p ≠ 0) :
    solitonShiftOmega p (-y) (-x) = solitonShiftOmega p x y := by
  simp only [solitonShiftOmega, cayleyE]
  rw [show -y - p = -(y + p) by ring, show -y + p = -(y - p) by ring,
    show -x - p = -(x + p) by ring, show -x + p = -(x - p) by ring,
    neg_div_neg_eq, neg_div_neg_eq]
  field_simp

/-- KdV specialization `ω_k(x, -x) = E(x, p) ^ 2`. -/
theorem solitonShiftOmega_kdv {p x : K} (hsub : x - p ≠ 0) (hadd : x + p ≠ 0) :
    solitonShiftOmega p x (-x) = (cayleyE x p) ^ 2 := by
  simp only [solitonShiftOmega, cayleyE]
  rw [show -x - p = -(x + p) by ring, show -x + p = -(x - p) by ring, neg_div_neg_eq]
  field_simp

/-- Two-soliton scattering phase `S_A = ((x - x')(y - y')) / ((x - y')(y - x'))` of AKP type. -/
def akpPhase (x y x' y' : K) : K := ((x - x') * (y - y')) / ((x - y') * (y - x'))
theorem akpPhase_def (x y x' y' : K) :
    akpPhase x y x' y' = ((x - x') * (y - y')) / ((x - y') * (y - x')) := by delta akpPhase; rfl
theorem akpPhase_symm (x y x' y' : K) : akpPhase x' y' x y = akpPhase x y x' y' := by
  simp only [akpPhase]; rw [show (x' - x) * (y' - y) = (x - x') * (y - y') by ring,
    show (x' - y) * (y' - x) = (x - y') * (y - x') by ring]

/-- Two-soliton scattering phase `S_B = (E(x, x') E(y, y')) / (E(x, y') E(y, x'))` of BKP type. -/
def bkpPhase (x y x' y' : K) : K :=
  (cayleyE x x' * cayleyE y y') / (cayleyE x y' * cayleyE y x')
theorem bkpPhase_def (x y x' y' : K) :
    bkpPhase x y x' y' = (cayleyE x x' * cayleyE y y') / (cayleyE x y' * cayleyE y x') := by
  delta bkpPhase; rfl
theorem bkpPhase_symm (x y x' y' : K) : bkpPhase x' y' x y = bkpPhase x y x' y' := by
  simp only [bkpPhase, cayleyE_swap x x', cayleyE_swap y y', cayleyE_swap x y',
    cayleyE_swap y x', neg_mul_neg, mul_comm (cayleyE x y') (cayleyE y x')]

/-- Two-soliton scattering phase `S_KDV = E(x, x') ^ 2` of KdV type. -/
def kdvPhase (x x' : K) : K := (cayleyE x x') ^ 2
theorem kdvPhase_def (x x' : K) : kdvPhase x x' = (cayleyE x x') ^ 2 := by delta kdvPhase; rfl

/-- Reduction of `akpPhase` to `kdvPhase` under `y = -x`, `y' = -x'`. -/
theorem akpPhase_kdv (x x' : K) : akpPhase x (-x) x' (-x') = kdvPhase x x' := by
  simp only [akpPhase, kdvPhase, cayleyE]
  rw [show (x - x') * (-x - -x') = -((x - x') ^ 2) by ring,
    show (x - -x') * (-x - x') = -((x + x') ^ 2) by ring, neg_div_neg_eq, div_pow]

/-- Coupling parameters `(η₁, η₂, η₃) = (E(p₂, p₃), E(p₃, p₁), E(p₁, p₂))`. -/
def couplingEta (p₁ p₂ p₃ : K) : K × K × K :=
  (cayleyE p₂ p₃, cayleyE p₃ p₁, cayleyE p₁ p₂)
theorem couplingEta_def (p₁ p₂ p₃ : K) :
    couplingEta p₁ p₂ p₃ = (cayleyE p₂ p₃, cayleyE p₃ p₁, cayleyE p₁ p₂) := by
  delta couplingEta; rfl

/-- Fundamental cyclic identity `η₁ + η₂ + η₃ + η₁ η₂ η₃ = 0` for `couplingEta`. -/
theorem eta_sum_add_prod {p₁ p₂ p₃ : K}
    (h₁₂ : p₁ + p₂ ≠ 0) (h₂₃ : p₂ + p₃ ≠ 0) (h₃₁ : p₃ + p₁ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    η₁ + η₂ + η₃ + η₁ * η₂ * η₃ = 0 := by
  simp only [couplingEta, cayleyE]; field_simp; ring

/-- Quadratic coupling identity relating `η₁² η₂² η₃²` and `η₁² + η₂² + η₃² - 2`. -/
theorem eta_sq_identity {p₁ p₂ p₃ : K}
    (h₁₂ : p₁ + p₂ ≠ 0) (h₂₃ : p₂ + p₃ ≠ 0) (h₃₁ : p₃ + p₁ ≠ 0) :
    let (η₁, η₂, η₃) := couplingEta p₁ p₂ p₃
    η₁ ^ 2 * η₂ ^ 2 * η₃ ^ 2 = η₁ ^ 2 + η₂ ^ 2 + η₃ ^ 2 - 2 +
      16 * p₁ * p₂ * p₃ / ((p₁ + p₂) * (p₂ + p₃) * (p₃ + p₁)) := by
  simp only [couplingEta, cayleyE]; field_simp; ring

end Phases

/-! ### 2. Generic phase-contraction recursion and subset-product expansion -/

section GenericPhaseTheta

variable {K : Type*} [Field K]

private def phaseContract (S : K → K → K → K → K) (m m' : K × K × K) : K × K × K :=
  (m'.1 * S m'.2.1 m'.2.2 m.2.1 m.2.2, m'.2.1, m'.2.2)

private def phaseThetaAux (S : K → K → K → K → K) : ℕ → List (K × K × K) → K
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, m :: ms => phaseThetaAux S n ms + m.1 * phaseThetaAux S n (ms.map (phaseContract S m))

private def phaseTheta (S : K → K → K → K → K) (ms : List (K × K × K)) : K :=
  phaseThetaAux S ms.length ms

private theorem phaseTheta_nil (S : K → K → K → K → K) : phaseTheta S [] = 1 := rfl
private theorem phaseTheta_cons (S : K → K → K → K → K) (m : K × K × K) (ms : List (K × K × K)) :
    phaseTheta S (m :: ms) = phaseTheta S ms + m.1 * phaseTheta S (ms.map (phaseContract S m)) := by
  simp only [phaseTheta, List.length_cons, phaseThetaAux, List.length_map]

private theorem phaseTheta_append_singleton (S : K → K → K → K → K)
    (hS : ∀ x y x' y', S x' y' x y = S x y x' y') (ms : List (K × K × K)) (m : K × K × K) :
    phaseTheta S (ms ++ [m]) =
      phaseTheta S ms + m.1 * phaseTheta S (ms.map (phaseContract S m)) := by
  have haux : ∀ (n : ℕ) (l : List (K × K × K)) (x : K × K × K), l.length = n →
      phaseTheta S (l ++ [x]) =
        phaseTheta S l + x.1 * phaseTheta S (l.map (phaseContract S x)) := by
    intro n; induction n with
    | zero =>
      rintro (_ | ⟨_, _⟩) x hl
      · simp [phaseTheta_nil, phaseTheta_cons]
      · simp at hl
    | succ n ih =>
      rintro (_ | ⟨a, as⟩) x hl
      · simp at hl
      · simp only [List.length_cons, Nat.succ.injEq] at hl
        have hS' : S x.2.1 x.2.2 a.2.1 a.2.2 = S a.2.1 a.2.2 x.2.1 x.2.2 := hS _ _ _ _
        have hcomm : (as.map (phaseContract S a)).map (phaseContract S (phaseContract S a x)) =
            (as.map (phaseContract S x)).map (phaseContract S a) := by
          simp only [List.map_map, Function.comp_def, phaseContract]
          exact List.map_congr_left fun c _ ↦ Prod.ext (by dsimp; ring) rfl
        simp only [List.cons_append, phaseTheta_cons, List.map_append, List.map_cons, List.map_nil]
        rw [ih as x hl, ih (as.map (phaseContract S a)) (phaseContract S a x) (by simpa using hl)]
        have hcomm' : List.map (phaseContract S (phaseContract S x a))
            (List.map (phaseContract S x) as) =
            List.map (phaseContract S (phaseContract S a x)) (List.map (phaseContract S a) as) := by
          rw [hcomm]; simp only [List.map_map, Function.comp_def, phaseContract]
        have hamp : (phaseContract S x a).1 = a.1 * S a.2.1 a.2.2 x.2.1 x.2.2 := rfl
        have hamp' : (phaseContract S a x).1 = x.1 * S a.2.1 a.2.2 x.2.1 x.2.2 := by
          simp only [phaseContract, hS']
        rw [hcomm', hamp, hamp']; ring
  exact haux ms.length ms m rfl

private def phaseSubsetTerm (S : K → K → K → K → K) {g : ℕ}
    (modes : Fin g → K × K × K) (I : Finset (Fin g)) : K :=
  (∏ i ∈ I, (modes i).1) *
    ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
      S (modes i).2.1 (modes i).2.2 (modes j).2.1 (modes j).2.2

private theorem finset_sum_fin_succ {α : Type*} [AddCommMonoid α] {g : ℕ}
    (f : Finset (Fin (g + 1)) → α) :
    (∑ I : Finset (Fin (g + 1)), f I) =
      (∑ I' : Finset (Fin g), f (I'.map (Fin.succEmb g))) +
        ∑ I' : Finset (Fin g), f (insert (0 : Fin (g + 1)) (I'.map (Fin.succEmb g))) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (g + 1))))
    (fun I ↦ (0 : Fin (g + 1)) ∉ I)]
  congr 1
  · refine (Finset.sum_bij (fun I' _ ↦ I'.map (Fin.succEmb g))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succ_ne_zero]⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective (Fin.succEmb g) h)
      (fun I hI ↦ ⟨I.preimage Fin.succ (Fin.succ_injective g).injOn, Finset.mem_univ _, by
        ext x; cases x using Fin.cases <;> simp [(Finset.mem_filter.mp hI).2]⟩)
      (fun _ _ ↦ rfl)).symm
  · refine (Finset.sum_bij (fun I' _ ↦ insert (0 : Fin (g + 1)) (I'.map (Fin.succEmb g)))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective (Fin.succEmb g) (by
        have he := congrArg (fun T : Finset (Fin (g + 1)) ↦ T.erase (0 : Fin (g + 1))) h
        simpa [Fin.succ_ne_zero] using he))
      (fun I hI ↦ ⟨(I.erase (0 : Fin (g + 1))).preimage Fin.succ (Fin.succ_injective g).injOn,
        Finset.mem_univ _, by
        have h0 : (0 : Fin (g + 1)) ∈ I := by simpa using (Finset.mem_filter.mp hI).2
        ext x; cases x using Fin.cases <;> simp [h0]⟩)
      (fun _ _ ↦ rfl)).symm

private theorem prod_pairs_succEmb {g : ℕ} (I' : Finset (Fin g))
    (φ : Fin (g + 1) → Fin (g + 1) → K) :
    (∏ i ∈ I'.map (Fin.succEmb g), ∏ j ∈ (I'.map (Fin.succEmb g)).filter (fun j ↦ i < j), φ i j) =
      ∏ i ∈ I', ∏ j ∈ I'.filter (fun j ↦ i < j), φ i.succ j.succ := by
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfilt : (I'.map (Fin.succEmb g)).filter (fun j ↦ (Fin.succEmb g i) < j) =
      (I'.filter (fun j ↦ i < j)).map (Fin.succEmb g) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map, Finset.mem_map]
    simp only [Fin.coe_succEmb]
    constructor
    · rintro ⟨⟨a, ha, hae⟩, hlt⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, by rw [← hae] at hlt; exact Fin.succ_lt_succ_iff.mp hlt⟩,
        hae⟩
    · rintro ⟨a, ha', hae⟩
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha'
      exact ⟨⟨a, ha, hae⟩, by rw [← hae]; exact Fin.succ_lt_succ_iff.mpr hlt⟩
  rw [hfilt, Finset.prod_map]; rfl

private theorem phaseThetaFin_eq_sum_powerset (S : K → K → K → K → K)
    (hS : ∀ x y x' y', S x' y' x y = S x y x' y') {g : ℕ} (modes : Fin g → K × K × K) :
    phaseTheta S (List.ofFn modes) = ∑ I : Finset (Fin g), phaseSubsetTerm S modes I := by
  induction g with
  | zero =>
    rw [Finset.univ_unique]
    have hempty : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    simp [phaseTheta_nil, phaseSubsetTerm, hempty]
  | succ g ih =>
    rw [List.ofFn_succ, phaseTheta_cons, finset_sum_fin_succ]
    have h1 : phaseTheta S (List.ofFn (fun i : Fin g ↦ modes i.succ)) =
        ∑ I' : Finset (Fin g), phaseSubsetTerm S modes (I'.map (Fin.succEmb g)) := by
      rw [ih (fun i : Fin g ↦ modes i.succ)]
      refine Finset.sum_congr rfl fun I' _ ↦ ?_
      simp only [phaseSubsetTerm]
      have hpp := prod_pairs_succEmb I'
        fun i j ↦ S (modes i).2.1 (modes i).2.2 (modes j).2.1 (modes j).2.2
      rw [hpp, Finset.prod_map]; rfl
    have h2 : (modes 0).1 *
        phaseTheta S ((List.ofFn (fun i : Fin g ↦ modes i.succ)).map (phaseContract S (modes 0))) =
        ∑ I' : Finset (Fin g), phaseSubsetTerm S modes (insert 0 (I'.map (Fin.succEmb g))) := by
      rw [List.map_ofFn,
        ih (phaseContract S (modes 0) ∘ fun i : Fin g ↦ modes i.succ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun I' _ ↦ ?_
      have hnot0 : (0 : Fin (g + 1)) ∉ I'.map (Fin.succEmb g) := by simp [Fin.succ_ne_zero]
      have h0filt : (insert (0 : Fin (g + 1)) (I'.map (Fin.succEmb g))).filter (fun j ↦ 0 < j) =
          I'.map (Fin.succEmb g) := by
        ext x; cases x using Fin.cases <;> simp [Fin.succ_pos]
      have hxfilt : ∀ x ∈ I'.map (Fin.succEmb g),
          (insert (0 : Fin (g + 1)) (I'.map (Fin.succEmb g))).filter (fun j ↦ x < j) =
            (I'.map (Fin.succEmb g)).filter (fun j ↦ x < j) := fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy.resolve_left (by
          rintro rfl; exact Fin.not_lt_zero _ hlt), hlt⟩, fun ⟨hy, hlt⟩ ↦ ⟨Or.inr hy, hlt⟩⟩
      have hpair :
          (∏ i ∈ insert (0 : Fin (g + 1)) (I'.map (Fin.succEmb g)),
            ∏ j ∈ (insert (0 : Fin (g + 1)) (I'.map (Fin.succEmb g))).filter (fun j ↦ i < j),
              S (modes i).2.1 (modes i).2.2 (modes j).2.1 (modes j).2.2) =
            (∏ j ∈ I'.map (Fin.succEmb g),
              S (modes 0).2.1 (modes 0).2.2 (modes j).2.1 (modes j).2.2) *
              ∏ i ∈ I'.map (Fin.succEmb g),
                ∏ j ∈ (I'.map (Fin.succEmb g)).filter (fun j ↦ i < j),
                  S (modes i).2.1 (modes i).2.2 (modes j).2.1 (modes j).2.2 := by
        rw [Finset.prod_insert hnot0, h0filt]; congr 1
        refine Finset.prod_congr rfl fun x hx ↦ ?_; rw [hxfilt x hx]
      simp only [phaseSubsetTerm, Function.comp_apply, phaseContract, Finset.prod_mul_distrib]
      have hpp := prod_pairs_succEmb I'
        fun i j ↦ S (modes i).2.1 (modes i).2.2 (modes j).2.1 (modes j).2.2
      rw [Finset.prod_insert hnot0, hpair, Finset.prod_map, Finset.prod_map, hpp]
      simp only [Fin.coe_succEmb]
      have hsym : (∏ x ∈ I', S (modes x.succ).2.1 (modes x.succ).2.2 (modes 0).2.1 (modes 0).2.2) =
          ∏ x ∈ I', S (modes 0).2.1 (modes 0).2.2 (modes x.succ).2.1 (modes x.succ).2.2 :=
        Finset.prod_congr rfl fun x _ ↦ hS _ _ _ _
      rw [hsym]; ring
    rw [h1, h2]

private theorem prod_pairs_orderEmb {g : ℕ} (I : Finset (Fin g)) (φ : Fin g → Fin g → K) :
    (∏ a : Fin I.card, ∏ b ∈ Finset.Ioi a, φ (I.orderEmbOfFin rfl a) (I.orderEmbOfFin rfl b)) =
      ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j), φ i j := by
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  have hlhs : (∏ a : Fin I.card, ∏ b ∈ Finset.Ioi a,
      φ (I.orderEmbOfFin rfl a) (I.orderEmbOfFin rfl b)) =
      ∏ p ∈ (Finset.univ : Finset (Fin I.card)).sigma (fun a ↦ Finset.Ioi a),
        φ (e p.1 : Fin g) (e p.2 : Fin g) := by
    rw [Finset.prod_sigma']; rfl
  have hrhs : (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j), φ i j) =
      ∏ p ∈ I.sigma (fun i ↦ I.filter (fun j ↦ i < j)), φ p.1 p.2 := by
    rw [Finset.prod_sigma']
  rw [hlhs, hrhs]
  refine Finset.prod_bij (fun p _ ↦ ⟨(e p.1 : Fin g), (e p.2 : Fin g)⟩)
    (fun p hp ↦ Finset.mem_sigma.mpr ⟨(e p.1).2, Finset.mem_filter.mpr
      ⟨(e p.2).2, e.lt_iff_lt.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)⟩⟩)
    (fun _ _ _ _ h ↦ Sigma.ext (e.injective (Subtype.ext (congrArg Sigma.fst h)))
      (heq_of_eq (e.injective (Subtype.ext (by
        have hs := congrArg Sigma.snd h; simpa [heq_iff_eq] using hs)))))
    (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨h2mem, hlt⟩ := Finset.mem_filter.mp h2
      refine ⟨⟨e.symm ⟨p.1, h1⟩, e.symm ⟨p.2, h2mem⟩⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (e.symm.lt_iff_lt.mpr hlt)⟩, ?_⟩
      ext <;> simp)
    (fun _ _ ↦ rfl)

end GenericPhaseTheta

/-! ### 3. General `g`-soliton AKP `Θ`-function and Cauchy determinant -/

section AKP

variable {K : Type*} [Field K]

/-- A soliton mode `(F, x, y)` of KP type `A`. -/
@[ext] structure AKPMode (K : Type*) where
  /-- Soliton amplitude `F`. -/
  amp : K
  /-- First spectral parameter `x`. -/
  paramX : K
  /-- Second spectral parameter `y`. -/
  paramY : K

/-- Contraction redefinition of mode `m'` upon differentiating with respect to mode `m`. -/
def akpContract (m m' : AKPMode K) : AKPMode K :=
  { m' with amp := m'.amp * akpPhase m'.paramX m'.paramY m.paramX m.paramY }
theorem akpContract_def (m m' : AKPMode K) : akpContract m m' =
    { m' with amp := m'.amp * akpPhase m'.paramX m'.paramY m.paramX m.paramY } := by
  delta akpContract; rfl
@[simp] theorem akpContract_amp (m m' : AKPMode K) :
    (akpContract m m').amp = m'.amp * akpPhase m'.paramX m'.paramY m.paramX m.paramY := by
  delta akpContract; rfl
@[simp] theorem akpContract_paramX (m m' : AKPMode K) :
    (akpContract m m').paramX = m'.paramX := by delta akpContract; rfl
@[simp] theorem akpContract_paramY (m m' : AKPMode K) :
    (akpContract m m').paramY = m'.paramY := by delta akpContract; rfl

/-- Rational `Θ`-function of KP type `A` defined via recursive phase contraction. -/
def thetaA (ms : List (AKPMode K)) : K :=
  phaseTheta akpPhase (ms.map fun m ↦ (m.amp, m.paramX, m.paramY))
@[simp] theorem thetaA_nil : thetaA ([] : List (AKPMode K)) = 1 := by delta thetaA; rfl
@[simp] theorem thetaA_cons (m : AKPMode K) (ms : List (AKPMode K)) :
    thetaA (m :: ms) = thetaA ms + m.amp * thetaA (ms.map (akpContract m)) := by
  simp only [thetaA, List.map_cons, phaseTheta_cons, List.map_map, Function.comp_def, akpContract,
    phaseContract]
theorem thetaA_singleton (m : AKPMode K) : thetaA [m] = 1 + m.amp := by simp
/-- Two-soliton AKP `Θ`-function expansion (`\label{Two-sol}`, `main.tex:206`). -/
theorem thetaA_pair (m₁ m₂ : AKPMode K) :
    thetaA [m₁, m₂] =
      1 + m₁.amp + m₂.amp + m₁.amp * m₂.amp * akpPhase m₁.paramX m₁.paramY m₂.paramX m₂.paramY := by
  simp only [thetaA_cons, thetaA_nil, List.map_cons, List.map_nil, akpContract_amp,
    akpPhase_symm m₁.paramX m₁.paramY m₂.paramX m₂.paramY]; ring

/-- Recursive derivative principle `∂Θ_g / ∂F^{(g-1)} = Θ'_{g-1}` on the last mode. -/
theorem thetaA_append_singleton (ms : List (AKPMode K)) (m : AKPMode K) :
    thetaA (ms ++ [m]) = thetaA ms + m.amp * thetaA (ms.map (akpContract m)) := by
  simp only [thetaA, List.map_append, List.map_cons, List.map_nil,
    phaseTheta_append_singleton akpPhase akpPhase_symm, List.map_map, Function.comp_def,
    akpContract, phaseContract]

/-- Indexed `g`-soliton AKP `Θ`-function on `modes : Fin g → AKPMode K`. -/
def thetaAFin {g : ℕ} (modes : Fin g → AKPMode K) : K := thetaA (List.ofFn modes)
theorem thetaAFin_def {g : ℕ} (modes : Fin g → AKPMode K) :
    thetaAFin modes = thetaA (List.ofFn modes) := by delta thetaAFin; rfl

/-- Subset-product summand for `I : Finset (Fin g)` in the expansion of `thetaAFin`. -/
def akpSubsetTerm {g : ℕ} (modes : Fin g → AKPMode K) (I : Finset (Fin g)) : K :=
  (∏ i ∈ I, (modes i).amp) * ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
    akpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY
theorem akpSubsetTerm_def {g : ℕ} (modes : Fin g → AKPMode K) (I : Finset (Fin g)) :
    akpSubsetTerm modes I = (∏ i ∈ I, (modes i).amp) *
      ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
        akpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY := by
  delta akpSubsetTerm; rfl

/-- Subset-product expansion of `thetaAFin` over all `I : Finset (Fin g)`. -/
theorem thetaAFin_eq_sum_powerset {g : ℕ} (modes : Fin g → AKPMode K) :
    thetaAFin modes = ∑ I : Finset (Fin g), akpSubsetTerm modes I := by
  rw [thetaAFin_def, thetaA, List.map_ofFn, phaseThetaFin_eq_sum_powerset akpPhase akpPhase_symm]
  rfl

/-- The `g × g` Cauchy-type Fredholm matrix `I + A` whose determinant equals `thetaAFin modes`. -/
def akpMatrix {g : ℕ} (modes : Fin g → AKPMode K) : Matrix (Fin g) (Fin g) K :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) +
    (modes i).amp * ((modes i).paramX - (modes i).paramY) / ((modes i).paramX - (modes j).paramY)
theorem akpMatrix_def {g : ℕ} (modes : Fin g → AKPMode K) :
    akpMatrix modes = Matrix.of fun i j ↦ (if i = j then 1 else 0) +
      (modes i).amp * ((modes i).paramX - (modes i).paramY) /
        ((modes i).paramX - (modes j).paramY) := by delta akpMatrix; rfl
@[simp, grind =] theorem akpMatrix_apply {g : ℕ} (modes : Fin g → AKPMode K) (i j : Fin g) :
    akpMatrix modes i j = (if i = j then 1 else 0) +
      (modes i).amp * ((modes i).paramX - (modes i).paramY) /
        ((modes i).paramX - (modes j).paramY) := by delta akpMatrix; rfl

private theorem prod_cauchySub_to_akpPhase {n : ℕ} (X Y : Fin n → K)
    (hXY : ∀ a b : Fin n, X a - Y b ≠ 0) :
    (∏ a : Fin n, (X a - Y a)) * ((∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (X b - X a) * (Y a - Y b)) /
      (∏ a : Fin n, ∏ b : Fin n, (X a - Y b))) =
      ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, akpPhase (X a) (Y a) (X b) (Y b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ (f := fun a ↦ X a - Y a),
      Fin.prod_univ_succ (f := fun a ↦ ∏ b ∈ Finset.Ioi a, (X b - X a) * (Y a - Y b)),
      Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]
    rw [Fin.prod_univ_succ (f := fun a ↦ ∏ b : Fin (n + 1), (X a - Y b))]
    simp_rw [Fin.prod_univ_succ]; rw [Finset.prod_mul_distrib]
    have hsucc := ih (fun a ↦ X a.succ) (fun a ↦ Y a.succ) (fun a b ↦ hXY a.succ b.succ)
    have hrhs_eq :
        ((∏ b ∈ Finset.Ioi (0 : Fin (n + 1)), akpPhase (X 0) (Y 0) (X b) (Y b)) *
          ∏ i : Fin n, ∏ b ∈ Finset.Ioi i.succ, akpPhase (X i.succ) (Y i.succ) (X b) (Y b)) =
          (∏ b : Fin n, akpPhase (X 0) (Y 0) (X b.succ) (Y b.succ)) *
            ∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
              akpPhase (X a.succ) (Y a.succ) (X b.succ) (Y b.succ) := by
      congr 1
      · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]; rfl
      · refine Finset.prod_congr rfl fun a _ ↦ ?_
        have hI : Finset.Ioi a.succ = (Finset.Ioi a).map (Fin.succEmb n) := by
          ext x; cases x using Fin.cases with
          | zero => simp
          | succ x => simp [Fin.succ_lt_succ_iff]
        rw [hI, Finset.prod_map]; rfl
    rw [hrhs_eq, ← hsucc]
    have h00 := hXY 0 0
    have h0b : (∏ b : Fin n, (X 0 - Y b.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ ↦ hXY 0 b.succ
    have ha0 : (∏ a : Fin n, (X a.succ - Y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ hXY a.succ 0
    have hab : (∏ a : Fin n, ∏ b : Fin n, (X a.succ - Y b.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦
        Finset.prod_ne_zero_iff.mpr fun b _ ↦ hXY a.succ b.succ
    have hrow0 : (∏ b : Fin n, (X b.succ - X 0) * (Y 0 - Y b.succ)) /
        ((∏ b : Fin n, (X 0 - Y b.succ)) * (∏ a : Fin n, (X a.succ - Y 0))) =
        ∏ b : Fin n, akpPhase (X 0) (Y 0) (X b.succ) (Y b.succ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp only [akpPhase]
      have h1 := hXY 0 b.succ
      have h2 : Y 0 - X b.succ ≠ 0 :=
        sub_ne_zero.mpr (fun he ↦ hXY b.succ 0 (sub_eq_zero.mpr he.symm))
      have h3 := hXY b.succ 0
      field_simp; ring
    have hsplit : (∏ x : Fin n, (X x.succ - Y 0) * ∏ i : Fin n, (X x.succ - Y i.succ)) =
        (∏ a : Fin n, (X a.succ - Y 0)) * ∏ a : Fin n, ∏ b : Fin n, (X a.succ - Y b.succ) :=
      Finset.prod_mul_distrib
    have hmul : (∏ x : Fin n, (X x.succ - X 0) * (Y 0 - Y x.succ)) =
        (∏ x : Fin n, (X x.succ - X 0)) * ∏ x : Fin n, (Y 0 - Y x.succ) :=
      Finset.prod_mul_distrib
    rw [← hrow0, hsplit, hmul]; field_simp

/-- **Cauchy determinant formula for `thetaAFin`**: whenever `x_i - y_j ≠ 0` for all `i, j`,
`thetaAFin modes = (akpMatrix modes).det`. -/
theorem thetaAFin_eq_det {g : ℕ} (modes : Fin g → AKPMode K)
    (hxy : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0) :
    thetaAFin modes = (akpMatrix modes).det := by
  let A : Matrix (Fin g) (Fin g) K := Matrix.of fun i j ↦
    (modes i).amp * ((modes i).paramX - (modes i).paramY) *
      Matrix.cauchySubMatrix (fun i ↦ (modes i).paramX) (fun j ↦ (modes j).paramY) i j
  have hmat : akpMatrix modes = A + Matrix.diagonal (fun _ ↦ (1 : K)) := by
    ext i j; simp only [akpMatrix_apply, A, Matrix.add_apply, Matrix.of_apply,
      Matrix.cauchySubMatrix_apply, Matrix.diagonal_apply, div_eq_mul_inv]; ring
  rw [hmat, Matrix.det_add_diagonal_eq_sum_principalMinor, thetaAFin_eq_sum_powerset]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [Finset.prod_const_one, one_mul, Matrix.principalMinor_def]
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  rw [← Matrix.det_reindex_self e.toEquiv.symm]
  have hsub : Matrix.reindex e.toEquiv.symm e.toEquiv.symm
      (A.submatrix (Subtype.val : I → Fin g) (Subtype.val : I → Fin g)) =
      Matrix.of fun a b : Fin I.card ↦
        ((modes (e a)).amp * ((modes (e a)).paramX - (modes (e a)).paramY)) *
          Matrix.cauchySubMatrix (fun a ↦ (modes (e a)).paramX)
            (fun b ↦ (modes (e b)).paramY) a b := by
    ext a b; simp [A, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.cauchySubMatrix_apply]
  rw [hsub, Matrix.det_mul_column, Matrix.det_cauchySubMatrix (fun a b ↦ hxy (e a) (e b)),
    Finset.prod_mul_distrib, mul_assoc, prod_cauchySub_to_akpPhase (fun a ↦ (modes (e a)).paramX)
      (fun a ↦ (modes (e a)).paramY) (fun a b ↦ hxy (e a) (e b)), akpSubsetTerm]
  congr 1
  · symm; refine Finset.prod_bij (fun a _ ↦ (e a : Fin g)) (fun a _ ↦ (e a).2)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  · exact (prod_pairs_orderEmb I fun i j ↦
      akpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY).symm

end AKP

/-! ### 4. General `g`-soliton BKP `τ`-function and Pfaffian representation -/

section BKP

variable {K : Type*} [Field K]

/-- A soliton mode `(f, x, y)` of BKP type. -/
@[ext] structure BKPMode (K : Type*) where
  /-- Soliton amplitude `f`. -/
  amp : K
  /-- First spectral parameter `x`. -/
  paramX : K
  /-- Second spectral parameter `y`. -/
  paramY : K

/-- Contraction redefinition of BKP mode `m'` with respect to `m`. -/
def bkpContract (m m' : BKPMode K) : BKPMode K :=
  { m' with amp := m'.amp * bkpPhase m'.paramX m'.paramY m.paramX m.paramY }
theorem bkpContract_def (m m' : BKPMode K) : bkpContract m m' =
    { m' with amp := m'.amp * bkpPhase m'.paramX m'.paramY m.paramX m.paramY } := by
  delta bkpContract; rfl
@[simp] theorem bkpContract_amp (m m' : BKPMode K) :
    (bkpContract m m').amp = m'.amp * bkpPhase m'.paramX m'.paramY m.paramX m.paramY := by
  delta bkpContract; rfl
@[simp] theorem bkpContract_paramX (m m' : BKPMode K) :
    (bkpContract m m').paramX = m'.paramX := by delta bkpContract; rfl
@[simp] theorem bkpContract_paramY (m m' : BKPMode K) :
    (bkpContract m m').paramY = m'.paramY := by delta bkpContract; rfl

/-- Rational `τ`-function of KP type `B`. -/
def tauB (ms : List (BKPMode K)) : K :=
  phaseTheta bkpPhase (ms.map fun m ↦ (m.amp, m.paramX, m.paramY))
@[simp] theorem tauB_nil : tauB ([] : List (BKPMode K)) = 1 := by delta tauB; rfl
@[simp] theorem tauB_cons (m : BKPMode K) (ms : List (BKPMode K)) :
    tauB (m :: ms) = tauB ms + m.amp * tauB (ms.map (bkpContract m)) := by
  simp only [tauB, List.map_cons, phaseTheta_cons, List.map_map, Function.comp_def, bkpContract,
    phaseContract]
theorem tauB_singleton (m : BKPMode K) : tauB [m] = 1 + m.amp := by simp
/-- Two-soliton BKP `τ`-function expansion (`main.tex:275`). -/
theorem tauB_pair (m₁ m₂ : BKPMode K) :
    tauB [m₁, m₂] =
      1 + m₁.amp + m₂.amp + m₁.amp * m₂.amp * bkpPhase m₁.paramX m₁.paramY m₂.paramX m₂.paramY := by
  simp only [tauB_cons, tauB_nil, List.map_cons, List.map_nil, bkpContract_amp,
    bkpPhase_symm m₁.paramX m₁.paramY m₂.paramX m₂.paramY]; ring

/-- Recursive derivative principle on the last mode for `tauB`. -/
theorem tauB_append_singleton (ms : List (BKPMode K)) (m : BKPMode K) :
    tauB (ms ++ [m]) = tauB ms + m.amp * tauB (ms.map (bkpContract m)) := by
  simp only [tauB, List.map_append, List.map_cons, List.map_nil,
    phaseTheta_append_singleton bkpPhase bkpPhase_symm, List.map_map, Function.comp_def,
    bkpContract, phaseContract]

/-- Indexed `g`-soliton BKP `τ`-function on `modes : Fin g → BKPMode K`. -/
def tauBFin {g : ℕ} (modes : Fin g → BKPMode K) : K := tauB (List.ofFn modes)
theorem tauBFin_def {g : ℕ} (modes : Fin g → BKPMode K) :
    tauBFin modes = tauB (List.ofFn modes) := by delta tauBFin; rfl

/-- Subset-product summand for `I : Finset (Fin g)` in the expansion of `tauBFin`. -/
def bkpSubsetTerm {g : ℕ} (modes : Fin g → BKPMode K) (I : Finset (Fin g)) : K :=
  (∏ i ∈ I, (modes i).amp) * ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
    bkpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY
theorem bkpSubsetTerm_def {g : ℕ} (modes : Fin g → BKPMode K) (I : Finset (Fin g)) :
    bkpSubsetTerm modes I = (∏ i ∈ I, (modes i).amp) *
      ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ i < j),
        bkpPhase (modes i).paramX (modes i).paramY (modes j).paramX (modes j).paramY := by
  delta bkpSubsetTerm; rfl

/-- Subset-product expansion of `tauBFin` over all `I : Finset (Fin g)`. -/
theorem tauBFin_eq_sum_powerset {g : ℕ} (modes : Fin g → BKPMode K) :
    tauBFin modes = ∑ I : Finset (Fin g), bkpSubsetTerm modes I := by
  rw [tauBFin_def, tauB, List.map_ofFn, phaseThetaFin_eq_sum_powerset bkpPhase bkpPhase_symm]
  rfl

/-- Spectral node vector `z : Fin (2 * g) → K` pairing `z_{2i} = x_i` and `z_{2i+1} = -y_i`. -/
def bkpNodes {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) : K :=
  if (i : ℕ) % 2 = 0 then (modes ⟨(i : ℕ) / 2, by omega⟩).paramX
  else -(modes ⟨(i : ℕ) / 2, by omega⟩).paramY
theorem bkpNodes_def {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) :
    bkpNodes modes i = if (i : ℕ) % 2 = 0 then (modes ⟨(i : ℕ) / 2, by omega⟩).paramX
      else -(modes ⟨(i : ℕ) / 2, by omega⟩).paramY := by delta bkpNodes; rfl

/-- Gauge weight vector `c : Fin (2 * g) → K` with `c_{2i} = f_i E(x_i, y_i)` and `c_{2i+1} = 1`. -/
def bkpWeights {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) : K :=
  if (i : ℕ) % 2 = 0 then (modes ⟨(i : ℕ) / 2, by omega⟩).amp *
    cayleyE (modes ⟨(i : ℕ) / 2, by omega⟩).paramX (modes ⟨(i : ℕ) / 2, by omega⟩).paramY
  else 1
theorem bkpWeights_def {g : ℕ} (modes : Fin g → BKPMode K) (i : Fin (2 * g)) :
    bkpWeights modes i = if (i : ℕ) % 2 = 0 then (modes ⟨(i : ℕ) / 2, by omega⟩).amp *
      cayleyE (modes ⟨(i : ℕ) / 2, by omega⟩).paramX (modes ⟨(i : ℕ) / 2, by omega⟩).paramY
    else 1 := by delta bkpWeights; rfl

/-- The `2g × 2g` alternating Schur-Pfaffian matrix `J_g + B` whose Pfaffian equals `tauBFin modes`.
-/
def bkpMatrix {g : ℕ} (modes : Fin g → BKPMode K) : Matrix (Fin (2 * g)) (Fin (2 * g)) K :=
  Matrix.symplecticBlockDiag g K + Matrix.of fun i j ↦
    if i = j then 0
    else bkpWeights modes i * bkpWeights modes j * cayleyE (bkpNodes modes i) (bkpNodes modes j)
theorem bkpMatrix_def {g : ℕ} (modes : Fin g → BKPMode K) :
    bkpMatrix modes = Matrix.symplecticBlockDiag g K + Matrix.of fun i j ↦ if i = j then 0
      else bkpWeights modes i * bkpWeights modes j *
        cayleyE (bkpNodes modes i) (bkpNodes modes j) := by delta bkpMatrix; rfl
@[simp, grind =] theorem bkpMatrix_apply {g : ℕ} (modes : Fin g → BKPMode K) (i j : Fin (2 * g)) :
    bkpMatrix modes i j = Matrix.symplecticBlockDiag g K i j + (if i = j then 0
      else bkpWeights modes i * bkpWeights modes j *
        cayleyE (bkpNodes modes i) (bkpNodes modes j)) := by delta bkpMatrix; simp

private theorem isAlternating_weightedCayley {n : ℕ} (z c : Fin n → K) :
    (Matrix.of fun i j : Fin n ↦
      if i = j then 0 else c i * c j * cayleyE (z i) (z j)).IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, Ne.symm hij, ↓reduceIte, cayleyE_swap (z j) (z i)]; ring,
    fun i ↦ by simp⟩

/-- `bkpMatrix modes` is alternating over every field `K`. -/
theorem isAlternating_bkpMatrix {g : ℕ} (modes : Fin g → BKPMode K) :
    (bkpMatrix modes).IsAlternating :=
  (Matrix.isAlternating_symplecticBlockDiag g K).add
    (isAlternating_weightedCayley (bkpNodes modes) (bkpWeights modes))

private def bkpWeightsUV {g : ℕ} (modes : Fin g → BKPMode K) (u v : Fin g → K)
    (i : Fin (2 * g)) : K :=
  if (i : ℕ) % 2 = 0 then u ⟨(i : ℕ) / 2, by omega⟩ * (modes ⟨(i : ℕ) / 2, by omega⟩).amp *
    cayleyE (modes ⟨(i : ℕ) / 2, by omega⟩).paramX (modes ⟨(i : ℕ) / 2, by omega⟩).paramY
  else v ⟨(i : ℕ) / 2, by omega⟩

private def bkpMatrixUV {g : ℕ} (modes : Fin g → BKPMode K) (u v : Fin g → K) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) K :=
  Matrix.symplecticBlockDiag g K + Matrix.of fun i j ↦
    if i = j then 0 else bkpWeightsUV modes u v i * bkpWeightsUV modes u v j *
      cayleyE (bkpNodes modes i) (bkpNodes modes j)

private theorem isAlternating_bkpMatrixUV {g : ℕ} (modes : Fin g → BKPMode K) (u v : Fin g → K) :
    (bkpMatrixUV modes u v).IsAlternating :=
  (Matrix.isAlternating_symplecticBlockDiag g K).add
    (isAlternating_weightedCayley (bkpNodes modes) (bkpWeightsUV modes u v))

private theorem tauBFin_eq_pfaffian_uv :
    ∀ {g : ℕ} (modes : Fin g → BKPMode K) (u v : Fin g → K),
      (∀ i : Fin g, (modes i).paramX + (modes i).paramY ≠ 0) →
      (∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0) →
      (∀ i j : Fin g, i ≠ j → (modes i).paramX + (modes j).paramX ≠ 0) →
      (∀ i j : Fin g, i ≠ j → (modes i).paramY + (modes j).paramY ≠ 0) →
      tauBFin (fun i ↦ { modes i with amp := (modes i).amp * u i * v i }) =
        (isAlternating_bkpMatrixUV modes u v).pfaffian
  | 0, _, _, _, _, _, _, _ => by simp [tauBFin_def]
  | g + 1, modes, u, v, hxy_add, hxy_sub, hxx, hyy => by
    let modes' := modes ∘ Fin.succ; let u' := u ∘ Fin.succ; let v' := v ∘ Fin.succ
    let x₀ := (modes 0).paramX; let y₀ := (modes 0).paramY
    let a₀ := u 0 * (modes 0).amp
    let w' := bkpWeightsUV modes u v
    let c' : Fin (2 * (g + 1)) → K := fun i ↦
      if i = 0 then cayleyE x₀ y₀ else if i = 1 then v 0 else w' i
    let M₀ := bkpMatrixUV modes (Fin.cons 0 u') v
    let M' : Matrix (Fin (2 * (g + 1))) (Fin (2 * (g + 1))) K := Matrix.of fun i j ↦
      (if 2 ≤ (i : ℕ) then Matrix.symplecticBlockDiag (g + 1) K i j else 0) +
        if i = j then 0 else c' i * c' j * cayleyE (bkpNodes modes i) (bkpNodes modes j)
    have hM₀ : M₀.IsAlternating := isAlternating_bkpMatrixUV _ _ _
    have hM' : M'.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
      ext i j; simp only [M', Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      have hsym := (Matrix.isAlternating_symplecticBlockDiag (g + 1) K).apply_symm i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, add_zero]
        split_ifs with h2
        · rw [(Matrix.isAlternating_symplecticBlockDiag (g + 1) K).diag_eq_zero]; simp
        · simp
      · have hJ : (if 2 ≤ (j : ℕ) then Matrix.symplecticBlockDiag (g + 1) K j i else 0) =
            -(if 2 ≤ (i : ℕ) then Matrix.symplecticBlockDiag (g + 1) K i j else 0) := by
          simp only [Matrix.symplecticBlockDiag_apply] at hsym ⊢
          split_ifs at hsym ⊢ <;> first | exact hsym | omega | simp
        rw [hJ]; simp only [hij, Ne.symm hij, ↓reduceIte, cayleyE_swap (bkpNodes modes j)
          (bkpNodes modes i)]; ring,
      fun i ↦ by
        simp only [M', Matrix.of_apply, ↓reduceIte, add_zero]
        split_ifs
        · exact (Matrix.isAlternating_symplecticBlockDiag (g + 1) K).diag_eq_zero i
        · rfl⟩
    have hE0 : cayleyE x₀ y₀ * cayleyE x₀ (-y₀) = 1 :=
      cayleyE_mul_neg_right (hxy_sub 0 0) (hxy_add 0)
    have hne01 : (0 : Fin (2 * (g + 1))) ≠ Fin.cast (by omega) (1 : Fin (2 * (g + 1))) :=
      Fin.ne_of_val_ne (by simp)
    have hmod1 : 1 % (2 * (g + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
    have hdiv1 : 1 % (2 * (g + 1)) / 2 = 0 := by omega
    have hM01 : bkpMatrixUV modes u v 0 (Fin.cast (by omega) (0 : Fin (2 * g + 1)).succ) =
        1 + a₀ * v 0 := by
      simp only [bkpMatrixUV, Matrix.add_apply, Matrix.of_apply, Matrix.symplecticBlockDiag_apply,
        bkpWeightsUV, bkpNodes, Fin.val_zero, Fin.val_cast, Fin.val_succ, zero_add]
      simp; linear_combination a₀ * v 0 * hE0
    have hM₀01 : M₀ 0 (Fin.cast (by omega) (0 : Fin (2 * g + 1)).succ) = 1 := by
      simp [M₀, bkpMatrixUV, Matrix.symplecticBlockDiag_apply, bkpWeightsUV, hmod1]
    have hM'01 : M' 0 (Fin.cast (by omega) (0 : Fin (2 * g + 1)).succ) = v 0 := by
      simp only [M', Matrix.of_apply, c', Fin.val_zero, Fin.val_cast, Fin.val_succ, zero_add,
        bkpNodes]
      simp [x₀, y₀]; linear_combination v 0 * hE0
    have hagree : ∀ (i j : Fin (2 * (g + 1))), 1 ≤ (i : ℕ) → 1 ≤ (j : ℕ) →
        bkpMatrixUV modes u v i j = M' i j ∧ M₀ i j = M' i j := by
      intro i j hi hj
      have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
      have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj
      have hw_M₀ : bkpWeightsUV modes (Fin.cons 0 u') v i = w' i := by
        simp only [w', bkpWeightsUV]
        by_cases hm : (i : ℕ) % 2 = 0
        · have hdiv_pos : 1 ≤ (i : ℕ) / 2 := by omega
          have hfin : (⟨(i : ℕ) / 2, by omega⟩ : Fin (g + 1)) =
              (⟨(i : ℕ) / 2 - 1, by omega⟩ : Fin g).succ := Fin.ext (by dsimp; omega)
          simp only [hm, ↓reduceIte, hfin, Fin.cons_succ]; rfl
        · simp [hm]
      have hw_M₀j : bkpWeightsUV modes (Fin.cons 0 u') v j = w' j := by
        simp only [w', bkpWeightsUV]
        by_cases hm : (j : ℕ) % 2 = 0
        · have hfin : (⟨(j : ℕ) / 2, by omega⟩ : Fin (g + 1)) =
              (⟨(j : ℕ) / 2 - 1, by omega⟩ : Fin g).succ := Fin.ext (by dsimp; omega)
          simp only [hm, ↓reduceIte, hfin, Fin.cons_succ]; rfl
        · simp [hm]
      have hc'i : c' i = w' i := by
        by_cases hi1 : i = 1
        · subst hi1
          have hfin0 : (⟨((1 : Fin (2 * (g + 1))) : ℕ) / 2, by omega⟩ : Fin (g + 1)) = 0 :=
            Fin.ext (by simp [hdiv1])
          simp [c', w', bkpWeightsUV, hmod1]
        · simp [c', hi0, hi1]
      have hc'j : c' j = w' j := by
        by_cases hj1 : j = 1
        · subst hj1
          have hfin0 : (⟨((1 : Fin (2 * (g + 1))) : ℕ) / 2, by omega⟩ : Fin (g + 1)) = 0 :=
            Fin.ext (by simp [hdiv1])
          simp [c', w', bkpWeightsUV, hmod1]
        · simp [c', hj0, hj1]
      have hJeq : (if 2 ≤ (i : ℕ) then Matrix.symplecticBlockDiag (g + 1) K i j else 0) =
          Matrix.symplecticBlockDiag (g + 1) K i j := by
        by_cases hi2 : 2 ≤ (i : ℕ)
        · simp [hi2]
        · simp only [hi2, ↓reduceIte, Matrix.symplecticBlockDiag_apply]
          split_ifs <;> first | rfl | omega
      simp only [M₀, bkpMatrixUV, M', Matrix.add_apply, Matrix.of_apply, hw_M₀, hw_M₀j, hc'i, hc'j,
        hJeq, w']; exact ⟨trivial, trivial⟩
    have hsplit_pf : (isAlternating_bkpMatrixUV modes u v).pfaffian =
        hM₀.pfaffian + a₀ * hM'.pfaffian := by
      rw [(isAlternating_bkpMatrixUV modes u v).pfaffian_succ, hM₀.pfaffian_succ, hM'.pfaffian_succ,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsubM : ((isAlternating_bkpMatrixUV modes u v).submatrix
            (fun j : Fin (2 * g) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
          (hM'.submatrix
            (fun j : Fin (2 * g) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian :=
        Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦
          (hagree _ _ (by simp) (by simp)).1
      have hsubM₀ : (hM₀.submatrix
            (fun j : Fin (2 * g) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
          (hM'.submatrix
            (fun j : Fin (2 * g) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian :=
        Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦
          (hagree _ _ (by simp) (by simp)).2
      rw [hsubM, hsubM₀]
      cases k using Fin.cases with
      | zero => rw [hM01, hM₀01, hM'01]; simp; ring
      | succ k' =>
        have hk0 : bkpMatrixUV modes u v 0 (Fin.cast (by omega) k'.succ.succ) =
            a₀ * M' 0 (Fin.cast (by omega) k'.succ.succ) := by
          have hne0 : (0 : Fin (2 * (g + 1))) ≠ Fin.cast (by omega) k'.succ.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hne1 : (Fin.cast (by omega) k'.succ.succ : Fin (2 * (g + 1))) ≠ 1 := by
            intro h; have := congrArg Fin.val h; simp [hmod1] at this
          have hw0 : bkpWeightsUV modes u v 0 = a₀ * cayleyE x₀ y₀ := by
            simp [bkpWeightsUV, a₀, x₀, y₀]
          have hJ0 :
              Matrix.symplecticBlockDiag (g + 1) K 0 (Fin.cast (by omega) k'.succ.succ) = 0 := by
            simp only [Matrix.symplecticBlockDiag_apply, Fin.val_zero, Fin.val_cast, Fin.val_succ]
            split_ifs <;> first | rfl | omega
          simp only [bkpMatrixUV, M', Matrix.add_apply, Matrix.of_apply, hJ0, zero_add, hne0,
            ↓reduceIte, hw0, c', hne0.symm, hne1, w']
          split_ifs <;> ring
        have hk₀ : M₀ 0 (Fin.cast (by omega) k'.succ.succ) = 0 := by
          have hne0 : (0 : Fin (2 * (g + 1))) ≠ Fin.cast (by omega) k'.succ.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hdiv0 : ¬ ((0 : ℕ) / 2 = ((k' : ℕ) + 2) / 2) := by omega
          simp only [M₀, bkpMatrixUV, Matrix.add_apply, Matrix.of_apply,
            Matrix.symplecticBlockDiag_apply, Fin.val_zero, Fin.val_cast, Fin.val_succ,
            hdiv0, ↓reduceIte, hne0, bkpWeightsUV, Nat.zero_mod, Nat.zero_div]
          simp
        rw [hk0, hk₀]; ring
    have hM₀_val : hM₀.pfaffian =
        tauBFin (fun i ↦ { modes' i with amp := (modes' i).amp * u' i * v' i }) := by
      rw [hM₀.pfaffian_succ, Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, pow_zero, one_mul, hM₀01]
        rw [tauBFin_eq_pfaffian_uv modes' u' v' (fun i ↦ hxy_add i.succ)
          (fun i j ↦ hxy_sub i.succ j.succ) (fun i j h ↦ hxx i.succ j.succ (Fin.succ_inj.ne.mpr h))
          (fun i j h ↦ hyy i.succ j.succ (Fin.succ_inj.ne.mpr h))]
        refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, M₀, bkpMatrixUV, Matrix.add_apply,
          Matrix.of_apply, Matrix.symplecticBlockDiag_apply, bkpWeightsUV, bkpNodes, Fin.val_cast,
          Fin.val_succ, modes', u', v']
        have ha_lt := a.isLt; have hb_lt := b.isLt
        have had : ((a : ℕ) + 2) / 2 = (a : ℕ) / 2 + 1 := by omega
        have hbd : ((b : ℕ) + 2) / 2 = (b : ℕ) / 2 + 1 := by omega
        have ham : ((a : ℕ) + 2) % 2 = (a : ℕ) % 2 := by omega
        have hbm : ((b : ℕ) + 2) % 2 = (b : ℕ) % 2 := by omega
        have ha_div : (a : ℕ) / 2 < g := by omega
        have hb_div : (b : ℕ) / 2 < g := by omega
        have ha_lt1 : ((a : ℕ) + 2) / 2 < g + 1 := by omega
        have hb_lt1 : ((b : ℕ) + 2) / 2 < g + 1 := by omega
        have ha_fin : (⟨((a : ℕ) + 2) / 2, ha_lt1⟩ : Fin (g + 1)) =
            (⟨(a : ℕ) / 2, ha_div⟩ : Fin g).succ := Fin.ext (by dsimp; omega)
        have hb_fin : (⟨((b : ℕ) + 2) / 2, hb_lt1⟩ : Fin (g + 1)) =
            (⟨(b : ℕ) / 2, hb_div⟩ : Fin g).succ := Fin.ext (by dsimp; omega)
        have hc_a : (Fin.cons (0 : K) (u ∘ Fin.succ) : Fin (g + 1) → K)
            ⟨((a : ℕ) + 2) / 2, ha_lt1⟩ = u (⟨(a : ℕ) / 2, ha_div⟩ : Fin g).succ := by
          rw [ha_fin, Fin.cons_succ]; rfl
        have hc_b : (Fin.cons (0 : K) (u ∘ Fin.succ) : Fin (g + 1) → K)
            ⟨((b : ℕ) + 2) / 2, hb_lt1⟩ = u (⟨(b : ℕ) / 2, hb_div⟩ : Fin g).succ := by
          rw [hb_fin, Fin.cons_succ]; rfl
        rw [hc_a, hc_b]
        simp only [had, hbd, ham, hbm, Nat.add_right_cancel_iff]
        by_cases hab : a = b
        · simp [hab]
        · simp [hab]
      · intro k _ hk0
        have hkpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hne0 : (0 : Fin (2 * (g + 1))) ≠ Fin.cast (by omega) k.succ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hdiv0 : ¬ ((0 : ℕ) / 2 = ((k : ℕ) + 1) / 2) := by omega
        have h0k : M₀ 0 (Fin.cast (by omega) k.succ) = 0 := by
          simp only [M₀, bkpMatrixUV, Matrix.add_apply, Matrix.of_apply,
            Matrix.symplecticBlockDiag_apply, Fin.val_zero, Fin.val_cast, Fin.val_succ,
            hdiv0, ↓reduceIte, hne0, bkpWeightsUV, Nat.zero_mod, Nat.zero_div]
          simp
        rw [h0k, mul_zero, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    have hM'_val : hM'.pfaffian = v 0 * tauBFin (fun i ↦
        bkpContract { modes 0 with amp := a₀ * v 0 }
          { modes' i with amp := (modes' i).amp * u' i * v' i }) := by
      by_cases hv0 : v 0 = 0
      · have hrow1 : ∀ j : Fin (2 * (g + 1)), M' 1 j = 0 := fun j ↦ by
          have hc1 : c' 1 = 0 := by simp [c', hv0]
          have hnot2 : ¬ (2 ≤ ((1 : Fin (2 * (g + 1))) : ℕ)) := by simp [hmod1]
          simp only [M', Matrix.of_apply, hnot2, ↓reduceIte, zero_add, hc1, zero_mul, ite_self]
        have hdet0 := Matrix.det_eq_zero_of_row_eq_zero 1 hrow1
        have hsq := hM'.pfaffian_sq_eq_det
        rw [hdet0, sq, mul_self_eq_zero] at hsq
        rw [hsq, hv0, zero_mul]
      · let d2 : Fin g → K := fun q ↦
          cayleyE x₀ (modes' q).paramX * cayleyE (-y₀) (modes' q).paramX
        let d21 : Fin g → K := fun q ↦
          cayleyE x₀ (-(modes' q).paramY) * cayleyE (-y₀) (-(modes' q).paramY)
        let P : Matrix (Fin (2 * (g + 1))) (Fin (2 * (g + 1))) K := Matrix.of fun i j ↦
          if i = j then 1
          else if (i : ℕ) = 0 ∧ 2 ≤ (j : ℕ) then M' 1 j / v 0
          else if (i : ℕ) = 1 ∧ 2 ≤ (j : ℕ) then -M' 0 j / v 0 else 0
        have hP_tri : P.IsUpperTriangular := fun i j hij ↦ by
          have hlt : (j : ℕ) < (i : ℕ) := hij
          simp only [P, Matrix.of_apply]
          split_ifs with heq h0 h1
          · subst heq; omega
          · omega
          · omega
          · rfl
        have hP_det : P.det = 1 := by
          rw [Matrix.det_of_isUpperTriangular hP_tri]
          exact Finset.prod_eq_one fun i _ ↦ by simp [P]
        have h0ne1 : (0 : Fin (2 * (g + 1))) ≠ 1 :=
          Fin.ne_of_val_ne (by simp [hmod1])
        have h01_or : ∀ x : Fin (2 * (g + 1)), (x : ℕ) < 2 → x = 0 ∨ x = 1 := fun x hx ↦ by
          rcases (show (x : ℕ) = 0 ∨ (x : ℕ) = 1 by omega) with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext (by simp [hmod1, h])
        have hne01_of_ge2 : ∀ x : Fin (2 * (g + 1)), 2 ≤ (x : ℕ) →
            (0 : Fin (2 * (g + 1))) ≠ x ∧ (1 : Fin (2 * (g + 1))) ≠ x := fun x hx ↦
          ⟨Fin.ne_of_val_ne (by simp; omega),
           Fin.ne_of_val_ne (by simp [hmod1]; omega)⟩
        have hsum_P : ∀ (k : Fin (2 * (g + 1))) (f : Fin (2 * (g + 1)) → K),
            (∑ r : Fin (2 * (g + 1)), P r k * f r) =
              if (k : ℕ) < 2 then f k else P 0 k * f 0 + P 1 k * f 1 + f k := by
          intro k f
          classical
          split_ifs with hk
          · rw [Finset.sum_eq_single k]
            · simp [P]
            · intro r _ hrk
              have hr11 : ¬ ((r : ℕ) = 1 ∧ 2 ≤ (k : ℕ)) := by omega
              simp only [P, Matrix.of_apply, hrk, hr11, ↓reduceIte]
              split_ifs with hr01
              · omega
              · simp
            · intro hmem; exact (hmem (Finset.mem_univ k)).elim
          · obtain ⟨hk0, hk1⟩ := hne01_of_ge2 k (by omega)
            rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, k} : Finset (Fin (2 * (g + 1)))))]
            · rw [Finset.sum_insert (by simp [h0ne1, hk0]),
                Finset.sum_insert (by simp [hk1]), Finset.sum_singleton]
              simp only [P, Matrix.of_apply, ↓reduceIte]; ring
            · intro r _ hr
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
              have hr1 : (r : ℕ) ≠ 1 := fun h ↦ hr.2.1 (Fin.ext (by simp [hmod1, h]))
              have hr01 : ¬ ((r : ℕ) = 0 ∧ 2 ≤ (k : ℕ)) := fun h ↦ hr0 h.1
              have hr11 : ¬ ((r : ℕ) = 1 ∧ 2 ≤ (k : ℕ)) := fun h ↦ hr1 h.1
              simp only [P, Matrix.of_apply, hr.2.2, hr01, hr11, ↓reduceIte, zero_mul]
        let M₁ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) K := v 0 • Matrix.symplecticBlockDiag 1 K
        let M₂ : Matrix (Fin (2 * g)) (Fin (2 * g)) K :=
          bkpMatrixUV modes' (fun q ↦ u' q * d2 q) (fun q ↦ v' q * d21 q)
        have hM₁ : M₁.IsAlternating := (Matrix.isAlternating_symplecticBlockDiag 1 K).smul (v 0)
        have hM₂ : M₂.IsAlternating := isAlternating_bkpMatrixUV _ _ _
        let B₁₂ : Matrix (Fin (2 * (1 + g))) (Fin (2 * (1 + g))) K := Matrix.blockDiagEven M₁ M₂
        have hcongr : P.transpose * M' * P =
            B₁₂.submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          have heq_sum :
              (∑ x : Fin (2 * (g + 1)), (∑ y : Fin (2 * (g + 1)), P y i * M' y x) * P x j) =
                ∑ y : Fin (2 * (g + 1)), P y i * (∑ x : Fin (2 * (g + 1)), P x j * M' y x) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
          rw [heq_sum]
          simp only [hsum_P j (fun x ↦ M' _ x), hsum_P i]
          have hM'10 : M' 1 0 = -v 0 := by
            have h01 := hM'.apply_symm 0 1
            have : (Fin.cast (by omega) (0 : Fin (2 * g + 1)).succ : Fin (2 * (g + 1))) = 1 :=
              Fin.ext (by simp [hmod1])
            rw [this] at hM'01; rw [h01, hM'01]
          have hM'01' : M' 0 1 = v 0 := by
            have : (Fin.cast (by omega) (0 : Fin (2 * g + 1)).succ : Fin (2 * (g + 1))) = 1 :=
              Fin.ext (by simp [hmod1])
            rwa [this] at hM'01
          by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2
          · simp only [hi, hj, ↓reduceIte, B₁₂, Matrix.submatrix_apply, Matrix.blockDiagEven_apply,
              Fin.val_cast, ↓reduceDIte]
            rcases h01_or i hi with rfl | rfl <;> rcases h01_or j hj with rfl | rfl <;>
              simp [M₁, Matrix.smul_apply, Matrix.symplecticBlockDiag_apply,
                hM'.diag_eq_zero, hM'01', hM'10, hmod1]
          · have hj2 : 2 ≤ (j : ℕ) := by omega
            obtain ⟨hj0, hj1⟩ := hne01_of_ge2 j hj2
            simp only [hi, hj, ↓reduceIte, B₁₂, Matrix.submatrix_apply, Matrix.blockDiagEven_apply,
              Fin.val_cast, ↓reduceDIte]
            have hP0j : P 0 j = M' 1 j / v 0 := by simp [P, hj0, hj2]
            have hP1j : P 1 j = -M' 0 j / v 0 := by simp [P, hj1, hj2, hmod1]
            rcases h01_or i hi with rfl | rfl
            · rw [hP0j, hP1j, hM'.diag_eq_zero 0, hM'01']; field_simp; ring
            · rw [hP0j, hP1j, hM'.diag_eq_zero 1, hM'10]; field_simp; ring
          · have hi2 : 2 ≤ (i : ℕ) := by omega
            obtain ⟨hi0, hi1⟩ := hne01_of_ge2 i hi2
            simp only [hi, hj, ↓reduceIte, B₁₂, Matrix.submatrix_apply, Matrix.blockDiagEven_apply,
              Fin.val_cast, ↓reduceDIte]
            have hP0i : P 0 i = M' 1 i / v 0 := by simp [P, hi0, hi2]
            have hP1i : P 1 i = -M' 0 i / v 0 := by simp [P, hi1, hi2, hmod1]
            rcases h01_or j hj with rfl | rfl
            · rw [hP0i, hP1i, hM'.diag_eq_zero 0, hM'10, hM'.apply_symm 0 i]; field_simp; ring
            · rw [hP0i, hP1i, hM'.diag_eq_zero 1, hM'01', hM'.apply_symm 1 i]; field_simp; ring
          · have hi2 : 2 ≤ (i : ℕ) := by omega
            have hj2 : 2 ≤ (j : ℕ) := by omega
            obtain ⟨hi0, hi1⟩ := hne01_of_ge2 i hi2
            obtain ⟨hj0, hj1⟩ := hne01_of_ge2 j hj2
            simp only [hi, hj, ↓reduceIte, B₁₂, Matrix.submatrix_apply, Matrix.blockDiagEven_apply,
              Fin.val_cast, ↓reduceDIte]
            by_cases hij : i = j
            · subst hij
              have hMi0 : M' i 0 = -M' 0 i := hM'.apply_symm 0 i
              have hMi1 : M' i 1 = -M' 1 i := hM'.apply_symm 1 i
              simp only [P, Matrix.of_apply, hi0, hi1, hi2, Fin.val_zero, Fin.val_one,
                true_and, ↓reduceIte, hM'.diag_eq_zero, hM'01', hM'10, hMi0, hMi1]
              have hsub_diag := hM₂.diag_eq_zero ⟨(i : ℕ) - 2, by omega⟩
              rw [hsub_diag]; field_simp; ring
            · have hP0i : P 0 i = M' 1 i / v 0 := by simp [P, hi0, hi2]
              have hP1i : P 1 i = -M' 0 i / v 0 := by simp [P, hi1, hi2, hmod1]
              have hP0j : P 0 j = M' 1 j / v 0 := by simp [P, hj0, hj2]
              have hP1j : P 1 j = -M' 0 j / v 0 := by simp [P, hj1, hj2, hmod1]
              have hsimp : P 0 i * (P 0 j * M' 0 0 + P 1 j * M' 0 1 + M' 0 j) +
                  P 1 i * (P 0 j * M' 1 0 + P 1 j * M' 1 1 + M' 1 j) +
                  (P 0 j * M' i 0 + P 1 j * M' i 1 + M' i j) =
                  M' i j + (M' 1 i * M' 0 j - M' 0 i * M' 1 j) / v 0 := by
                rw [hP0i, hP1i, hP0j, hP1j, hM'.diag_eq_zero 0, hM'.diag_eq_zero 1, hM'01', hM'10,
                  hM'.apply_symm 0 i, hM'.apply_symm 1 i]; field_simp; ring
              rw [hsimp]
              let i' : Fin (2 * g) := ⟨(i : ℕ) - 2, by omega⟩
              let j' : Fin (2 * g) := ⟨(j : ℕ) - 2, by omega⟩
              have hi'j' : i' ≠ j' := fun h ↦ hij (Fin.ext (by
                have := congrArg Fin.val h; simp [i', j'] at this; omega))
              have hd_i : (i : ℕ) / 2 = (i' : ℕ) / 2 + 1 := by dsimp [i']; omega
              have hd_j : (j : ℕ) / 2 = (j' : ℕ) / 2 + 1 := by dsimp [j']; omega
              have hm_i : (i : ℕ) % 2 = (i' : ℕ) % 2 := by dsimp [i']; omega
              have hm_j : (j : ℕ) % 2 = (j' : ℕ) % 2 := by dsimp [j']; omega
              have hf_i : (⟨(i : ℕ) / 2, by omega⟩ : Fin (g + 1)) =
                  (⟨(i' : ℕ) / 2, by omega⟩ : Fin g).succ := Fin.ext (by dsimp; omega)
              have hf_j : (⟨(j : ℕ) / 2, by omega⟩ : Fin (g + 1)) =
                  (⟨(j' : ℕ) / 2, by omega⟩ : Fin g).succ := Fin.ext (by dsimp; omega)
              have hz_i : bkpNodes modes i = bkpNodes modes' i' := by
                simp only [bkpNodes, hm_i, hf_i, modes', Function.comp_apply]
              have hz_j : bkpNodes modes j = bkpNodes modes' j' := by
                simp only [bkpNodes, hm_j, hf_j, modes', Function.comp_apply]
              have hc_0j : M' 0 j = cayleyE x₀ y₀ * c' j * cayleyE x₀ (bkpNodes modes' j') := by
                simp only [M', Matrix.of_apply, c', hj0.symm, hj1.symm, ↓reduceIte,
                  show ¬ (2 ≤ ((0 : Fin (2 * (g + 1))) : ℕ)) by simp, hz_j]
                simp [bkpNodes, x₀, hj0]
              have hc_0i : M' 0 i = cayleyE x₀ y₀ * c' i * cayleyE x₀ (bkpNodes modes' i') := by
                simp only [M', Matrix.of_apply, c', hi0.symm, hi1.symm, ↓reduceIte,
                  show ¬ (2 ≤ ((0 : Fin (2 * (g + 1))) : ℕ)) by simp, hz_i]
                simp [bkpNodes, x₀, hi0]
              have hc_1j : M' 1 j = v 0 * c' j * cayleyE (-y₀) (bkpNodes modes' j') := by
                simp only [M', Matrix.of_apply, c', hj0.symm, hj1.symm, ↓reduceIte,
                  show ¬ (2 ≤ ((1 : Fin (2 * (g + 1))) : ℕ)) by simp [hmod1], hz_j]
                simp [bkpNodes, y₀, hdiv1, hj1]
              have hc_1i : M' 1 i = v 0 * c' i * cayleyE (-y₀) (bkpNodes modes' i') := by
                simp only [M', Matrix.of_apply, c', hi0.symm, hi1.symm, ↓reduceIte,
                  show ¬ (2 ≤ ((1 : Fin (2 * (g + 1))) : ℕ)) by simp [hmod1], hz_i]
                simp [bkpNodes, y₀, hdiv1, hi1]
              have hc_ij : M' i j = Matrix.symplecticBlockDiag g K i' j' +
                  c' i * c' j * cayleyE (bkpNodes modes' i') (bkpNodes modes' j') := by
                simp only [M', Matrix.of_apply, hi2, ↓reduceIte, hij,
                  Matrix.symplecticBlockDiag_apply, hd_i, hd_j, hm_i, hm_j,
                  Nat.add_right_cancel_iff, hz_i, hz_j]
              have hM2_ij : M₂ i' j' = Matrix.symplecticBlockDiag g K i' j' +
                  (c' i * (cayleyE x₀ (bkpNodes modes' i') * cayleyE (-y₀) (bkpNodes modes' i'))) *
                  (c' j * (cayleyE x₀ (bkpNodes modes' j') * cayleyE (-y₀) (bkpNodes modes' j'))) *
                  cayleyE (bkpNodes modes' i') (bkpNodes modes' j') := by
                have hwi : bkpWeightsUV modes' (fun q ↦ u' q * d2 q) (fun q ↦ v' q * d21 q) i' =
                    c' i * (cayleyE x₀ (bkpNodes modes' i') *
                      cayleyE (-y₀) (bkpNodes modes' i')) := by
                  simp only [c', hi0.symm, hi1.symm, ↓reduceIte, w', bkpWeightsUV, hm_i, hf_i,
                    bkpNodes, d2, d21, u', v', modes', Function.comp_apply]
                  split_ifs <;> ring
                have hwj : bkpWeightsUV modes' (fun q ↦ u' q * d2 q) (fun q ↦ v' q * d21 q) j' =
                    c' j * (cayleyE x₀ (bkpNodes modes' j') *
                      cayleyE (-y₀) (bkpNodes modes' j')) := by
                  simp only [c', hj0.symm, hj1.symm, ↓reduceIte, w', bkpWeightsUV, hm_j, hf_j,
                    bkpNodes, d2, d21, u', v', modes', Function.comp_apply]
                  split_ifs <;> ring
                simp only [M₂, bkpMatrixUV, Matrix.add_apply, Matrix.of_apply, hi'j', ↓reduceIte,
                  hwi, hwj]
              rw [hc_0i, hc_0j, hc_1i, hc_1j, hc_ij, hM2_ij]
              have hnode_nz : ∀ x : Fin (2 * g),
                  x₀ + bkpNodes modes' x ≠ 0 ∧ -y₀ + bkpNodes modes' x ≠ 0 := fun x ↦ by
                have hfx : (⟨(x : ℕ) / 2, by omega⟩ : Fin g).succ ≠ 0 := Fin.succ_ne_zero _
                by_cases hx : (x : ℕ) % 2 = 0
                · simp only [bkpNodes, hx, ↓reduceIte, modes', Function.comp_apply]
                  exact ⟨hxx 0 _ hfx.symm, by rw [add_comm, ← sub_eq_add_neg]; exact hxy_sub _ 0⟩
                · simp only [bkpNodes, hx, ↓reduceIte, modes', Function.comp_apply]
                  exact ⟨by rw [← sub_eq_add_neg]; exact hxy_sub 0 _, by
                    rw [← neg_add]; exact neg_ne_zero.mpr (hyy 0 _ hfx.symm)⟩
              have hadd_ij : bkpNodes modes' i' + bkpNodes modes' j' ≠ 0 := by
                let p : Fin g := ⟨(i' : ℕ) / 2, by omega⟩
                let q : Fin g := ⟨(j' : ℕ) / 2, by omega⟩
                have ha2 := Nat.mod_two_eq_zero_or_one (i' : ℕ)
                have hb2 := Nat.mod_two_eq_zero_or_one (j' : ℕ)
                by_cases hpq : p = q
                · have hne : (i' : ℕ) % 2 ≠ (j' : ℕ) % 2 := fun h ↦ hi'j' (Fin.ext (by
                    have := congrArg Fin.val hpq; dsimp [p, q] at this; omega))
                  rcases ha2 with ha | ha <;> rcases hb2 with hb | hb
                  · exact (hne (ha.trans hb.symm)).elim
                  · have hni : bkpNodes modes' i' = (modes p.succ).paramX := by
                      simp [bkpNodes, ha, modes', p]
                    have hnj : bkpNodes modes' j' = -(modes q.succ).paramY := by
                      simp [bkpNodes, hb, modes', q]
                    rw [hni, hnj, hpq, ← sub_eq_add_neg]; exact hxy_sub q.succ q.succ
                  · have hni : bkpNodes modes' i' = -(modes p.succ).paramY := by
                      simp [bkpNodes, ha, modes', p]
                    have hnj : bkpNodes modes' j' = (modes q.succ).paramX := by
                      simp [bkpNodes, hb, modes', q]
                    rw [hni, hnj, hpq, add_comm, ← sub_eq_add_neg]; exact hxy_sub q.succ q.succ
                  · exact (hne (ha.trans hb.symm)).elim
                · have hne : p.succ ≠ q.succ := Fin.succ_inj.ne.mpr hpq
                  rcases ha2 with ha | ha <;> rcases hb2 with hb | hb
                  · have hni : bkpNodes modes' i' = (modes p.succ).paramX := by
                      simp [bkpNodes, ha, modes', p]
                    have hnj : bkpNodes modes' j' = (modes q.succ).paramX := by
                      simp [bkpNodes, hb, modes', q]
                    rw [hni, hnj]; exact hxx p.succ q.succ hne
                  · have hni : bkpNodes modes' i' = (modes p.succ).paramX := by
                      simp [bkpNodes, ha, modes', p]
                    have hnj : bkpNodes modes' j' = -(modes q.succ).paramY := by
                      simp [bkpNodes, hb, modes', q]
                    rw [hni, hnj, ← sub_eq_add_neg]; exact hxy_sub p.succ q.succ
                  · have hni : bkpNodes modes' i' = -(modes p.succ).paramY := by
                      simp [bkpNodes, ha, modes', p]
                    have hnj : bkpNodes modes' j' = (modes q.succ).paramX := by
                      simp [bkpNodes, hb, modes', q]
                    rw [hni, hnj, add_comm, ← sub_eq_add_neg]; exact hxy_sub q.succ p.succ
                  · have hni : bkpNodes modes' i' = -(modes p.succ).paramY := by
                      simp [bkpNodes, ha, modes', p]
                    have hnj : bkpNodes modes' j' = -(modes q.succ).paramY := by
                      simp [bkpNodes, hb, modes', q]
                    rw [hni, hnj, ← neg_add]; exact neg_ne_zero.mpr (hyy p.succ q.succ hne)
              have hxy0 : x₀ + y₀ ≠ 0 := hxy_add 0
              have hxy0_comm : y₀ + x₀ ≠ 0 := by rw [add_comm]; exact hxy0
              have hxy0' := hxy_sub 0 0
              have hi0' := (hnode_nz i').1; have hi1' := (hnode_nz i').2
              have hj0' := (hnode_nz j').1; have hj1' := (hnode_nz j').2
              clear_value x₀ y₀
              simp only [cayleyE]
              field_simp [hxy0, hxy0_comm, hxy0', hi0', hi1', hj0', hj1', hadd_ij]; ring
        have hpf_congr := hM'.pfaffian_congr P
        rw [hP_det, one_mul] at hpf_congr
        have hpf_M' : hM'.pfaffian = (hM₁.blockDiagEven hM₂).pfaffian :=
          hpf_congr.symm.trans (Matrix.IsAlternating.pfaffian_eq_of_eq (hM'.congr P)
            (hM₁.blockDiagEven hM₂) (by omega) (fun a b ↦ congrFun (congrFun hcongr a) b))
        rw [hpf_M', hM₁.pfaffian_blockDiagEven hM₂,
          show hM₁.pfaffian = v 0 from by
            rw [Matrix.IsAlternating.pfaffian_eq_of_eq hM₁
              ((Matrix.isAlternating_symplecticBlockDiag 1 K).smul (v 0)) rfl (fun _ _ ↦ rfl),
              (Matrix.isAlternating_symplecticBlockDiag 1 K).pfaffian_smul (v 0),
              Matrix.pfaffian_symplecticBlockDiag, pow_one, mul_one]]
        congr 1
        rw [← tauBFin_eq_pfaffian_uv modes' (fun q ↦ u' q * d2 q) (fun q ↦ v' q * d21 q)
          (fun i ↦ hxy_add i.succ) (fun i j ↦ hxy_sub i.succ j.succ)
          (fun i j h ↦ hxx i.succ j.succ (Fin.succ_inj.ne.mpr h))
          (fun i j h ↦ hyy i.succ j.succ (Fin.succ_inj.ne.mpr h))]
        congr 1; funext q
        have hphase : d2 q * d21 q = bkpPhase (modes' q).paramX (modes' q).paramY x₀ y₀ := by
          dsimp [d2, d21]
          rw [bkpPhase_symm, bkpPhase_def, cayleyE_neg_neg,
            ← cayleyE_neg_neg (-y₀) (modes' q).paramX, neg_neg]
          by_cases h1 : x₀ + (modes' q).paramY = 0
          · have h1n : x₀ - -(modes' q).paramY = 0 := by linear_combination h1
            simp [cayleyE, h1, h1n]
          · by_cases h2 : y₀ + (modes' q).paramX = 0
            · have h2n : y₀ - -(modes' q).paramX = 0 := by linear_combination h2
              simp [cayleyE, h2, h2n]
            · have hc1 : cayleyE x₀ (modes' q).paramY * cayleyE x₀ (-(modes' q).paramY) = 1 :=
                cayleyE_mul_neg_right (hxy_sub 0 q.succ) h1
              have hc2 : cayleyE y₀ (modes' q).paramX * cayleyE y₀ (-(modes' q).paramX) = 1 :=
                cayleyE_mul_neg_right
                  (fun h ↦ by
                    dsimp [modes', y₀] at h; exact hxy_sub q.succ 0 (by linear_combination -h)) h2
              have hnz1 : cayleyE x₀ (modes' q).paramY ≠ 0 :=
                left_ne_zero_of_mul_eq_one hc1
              have hnz2 : cayleyE y₀ (modes' q).paramX ≠ 0 :=
                left_ne_zero_of_mul_eq_one hc2
              rw [eq_div_iff (mul_ne_zero hnz1 hnz2)]
              calc
                (cayleyE x₀ (modes' q).paramX * cayleyE y₀ (-(modes' q).paramX)) *
                    (cayleyE x₀ (-(modes' q).paramY) * cayleyE y₀ (modes' q).paramY) *
                    (cayleyE x₀ (modes' q).paramY * cayleyE y₀ (modes' q).paramX)
                  = (cayleyE x₀ (modes' q).paramX * cayleyE y₀ (modes' q).paramY) *
                      ((cayleyE x₀ (modes' q).paramY * cayleyE x₀ (-(modes' q).paramY)) *
                       (cayleyE y₀ (modes' q).paramX * cayleyE y₀ (-(modes' q).paramX))) := by ring
                _ = cayleyE x₀ (modes' q).paramX * cayleyE y₀ (modes' q).paramY := by
                      rw [hc1, hc2, mul_one, mul_one]
        ext <;> simp only [bkpContract]
        rw [← hphase]; ring
    rw [hsplit_pf, hM₀_val, hM'_val, tauBFin_def, List.ofFn_succ, tauB_cons, tauBFin_def,
      tauBFin_def, List.map_ofFn]
    simp only [a₀, modes', u', v']
    have hmul0 : (modes 0).amp * u 0 * v 0 = u 0 * (modes 0).amp * v 0 := by ring
    rw [hmul0]
    have h2 :
        (List.ofFn (bkpContract (BKPMode.mk (u 0 * (modes 0).amp * v 0) (modes 0).paramX
          (modes 0).paramY) ∘ fun i ↦ BKPMode.mk ((modes i.succ).amp * u i.succ * v i.succ)
          (modes i.succ).paramX (modes i.succ).paramY)) =
        List.ofFn fun i ↦ bkpContract (BKPMode.mk (u 0 * (modes 0).amp * v 0) (modes 0).paramX
          (modes 0).paramY) (BKPMode.mk ((modes i.succ).amp * u i.succ * v i.succ)
          (modes i.succ).paramX (modes i.succ).paramY) := rfl
    rw [h2]; simp only [Function.comp_apply]; ring

/-- **Pfaffian representation of `tauBFin`**: over any field `K`, under the nondegeneracy
conditions ensuring all denominators are nonzero,
`tauBFin modes = (isAlternating_bkpMatrix modes).pfaffian`. -/
theorem tauBFin_eq_pfaffian {g : ℕ} (modes : Fin g → BKPMode K)
    (hxy_add : ∀ i : Fin g, (modes i).paramX + (modes i).paramY ≠ 0)
    (hxy_sub : ∀ i j : Fin g, (modes i).paramX - (modes j).paramY ≠ 0)
    (hxx : ∀ i j : Fin g, i ≠ j → (modes i).paramX + (modes j).paramX ≠ 0)
    (hyy : ∀ i j : Fin g, i ≠ j → (modes i).paramY + (modes j).paramY ≠ 0) :
    tauBFin modes = (isAlternating_bkpMatrix modes).pfaffian := by
  have h := tauBFin_eq_pfaffian_uv modes (fun _ ↦ 1) (fun _ ↦ 1) hxy_add hxy_sub hxx hyy
  have hL : (fun i ↦ { modes i with amp := (modes i).amp * 1 * 1 }) = modes := by
    funext i; ext <;> simp
  rw [hL] at h
  exact h.trans (Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ by
    simp [bkpMatrixUV, bkpMatrix, bkpWeightsUV, bkpWeights])

end BKP

/-! ### 5. KdV specialization and discrete lattice shifts -/

section KDVAndShifts

variable {K : Type*} [Field K]

/-- A soliton mode `(F, x)` of KdV type (`y = -x`). -/
@[ext] structure KDVMode (K : Type*) where
  /-- Soliton amplitude `F`. -/
  amp : K
  /-- Spectral parameter `x`. -/
  paramX : K

/-- Embedding of a KdV mode `(F, x)` into an AKP mode `(F, x, -x)`. -/
def kdvToAKPMode (m : KDVMode K) : AKPMode K := ⟨m.amp, m.paramX, -m.paramX⟩
theorem kdvToAKPMode_def (m : KDVMode K) :
    kdvToAKPMode m = ⟨m.amp, m.paramX, -m.paramX⟩ := by delta kdvToAKPMode; rfl

/-- Contraction redefinition of KdV mode `m'` with respect to `m`. -/
def kdvContract (m m' : KDVMode K) : KDVMode K :=
  { m' with amp := m'.amp * kdvPhase m'.paramX m.paramX }
theorem kdvContract_def (m m' : KDVMode K) :
    kdvContract m m' = { m' with amp := m'.amp * kdvPhase m'.paramX m.paramX } := by
  delta kdvContract; rfl

/-- Rational `Θ`-function of KdV type via recursive contraction with phase `S_KDV`. -/
def thetaKDV (ms : List (KDVMode K)) : K :=
  phaseTheta (fun x _ x' _ ↦ kdvPhase x x') (ms.map fun m ↦ (m.amp, m.paramX, -m.paramX))
@[simp] theorem thetaKDV_nil : thetaKDV ([] : List (KDVMode K)) = 1 := by delta thetaKDV; rfl
@[simp] theorem thetaKDV_cons (m : KDVMode K) (ms : List (KDVMode K)) :
    thetaKDV (m :: ms) = thetaKDV ms + m.amp * thetaKDV (ms.map (kdvContract m)) := by
  simp only [thetaKDV, List.map_cons, phaseTheta_cons, List.map_map, Function.comp_def,
    kdvContract, phaseContract]

/-- Indexed `g`-soliton KdV `Θ`-function on `modes : Fin g → KDVMode K`. -/
def thetaKDVFin {g : ℕ} (modes : Fin g → KDVMode K) : K := thetaKDV (List.ofFn modes)
theorem thetaKDVFin_def {g : ℕ} (modes : Fin g → KDVMode K) :
    thetaKDVFin modes = thetaKDV (List.ofFn modes) := by delta thetaKDVFin; rfl

/-- Exact identification of `thetaKDV` with the `y = -x` specialization of `thetaA`. -/
theorem thetaKDV_eq_thetaA (ms : List (KDVMode K)) :
    thetaKDV ms = thetaA (ms.map kdvToAKPMode) := by
  have haux : ∀ (n : ℕ) (l : List (KDVMode K)), l.length = n →
      thetaKDV l = thetaA (l.map kdvToAKPMode) := by
    intro n; induction n with
    | zero => rintro (_ | ⟨_, _⟩) hl <;> simp at hl ⊢
    | succ n ih =>
      rintro (_ | ⟨m, ms⟩) hl
      · simp at hl
      · simp only [List.length_cons, Nat.succ.injEq] at hl
        rw [thetaKDV_cons, List.map_cons, thetaA_cons, ih ms hl, List.map_map]
        have hmap : ms.map (akpContract (kdvToAKPMode m) ∘ kdvToAKPMode) =
            (ms.map (kdvContract m)).map kdvToAKPMode := by
          rw [List.map_map]; refine List.map_congr_left fun m' _ ↦ ?_
          ext <;> simp [akpContract_def, kdvToAKPMode_def, kdvContract_def, akpPhase_kdv]
        rw [hmap, ← ih (ms.map (kdvContract m)) (by simpa using hl)]; rfl
  exact haux ms.length ms rfl

theorem thetaKDVFin_eq_thetaAFin {g : ℕ} (modes : Fin g → KDVMode K) :
    thetaKDVFin modes = thetaAFin (kdvToAKPMode ∘ modes) := by
  rw [thetaKDVFin_def, thetaKDV_eq_thetaA, thetaAFin_def, List.map_ofFn]

/-- Discrete lattice shift on a single AKP mode (`\label{shifts}`): `F ↦ F ω_k(x, y)`. -/
def shiftAKPMode (p : K) (m : AKPMode K) : AKPMode K :=
  { m with amp := m.amp * solitonShiftOmega p m.paramX m.paramY }
theorem shiftAKPMode_def (p : K) (m : AKPMode K) :
    shiftAKPMode p m = { m with amp := m.amp * solitonShiftOmega p m.paramX m.paramY } := by
  delta shiftAKPMode; rfl
/-- Discrete lattice shift mapped across a list of AKP modes (`\label{shifts}`). -/
def shiftAKPModes (p : K) (ms : List (AKPMode K)) : List (AKPMode K) := ms.map (shiftAKPMode p)
theorem shiftAKPModes_def (p : K) (ms : List (AKPMode K)) :
    shiftAKPModes p ms = ms.map (shiftAKPMode p) := by delta shiftAKPModes; rfl
/-- Discrete lattice shift mapped across an indexed family of AKP modes (`\label{shifts}`). -/
def shiftAKPModesFin {g : ℕ} (p : K) (modes : Fin g → AKPMode K) : Fin g → AKPMode K :=
  fun i ↦ shiftAKPMode p (modes i)
theorem shiftAKPModesFin_def {g : ℕ} (p : K) (modes : Fin g → AKPMode K) :
    shiftAKPModesFin p modes = fun i ↦ shiftAKPMode p (modes i) := by delta shiftAKPModesFin; rfl
theorem shiftAKPModes_comm (p q : K) (ms : List (AKPMode K)) :
    shiftAKPModes p (shiftAKPModes q ms) = shiftAKPModes q (shiftAKPModes p ms) := by
  simp only [shiftAKPModes_def, List.map_map]; refine List.map_congr_left fun m _ ↦ ?_
  ext <;> simp [shiftAKPMode_def]; ring

/-- Discrete lattice shift on a single BKP mode (`\label{shifts}`): `f ↦ f ω_k(x, y)`. -/
def shiftBKPMode (p : K) (m : BKPMode K) : BKPMode K :=
  { m with amp := m.amp * solitonShiftOmega p m.paramX m.paramY }
theorem shiftBKPMode_def (p : K) (m : BKPMode K) :
    shiftBKPMode p m = { m with amp := m.amp * solitonShiftOmega p m.paramX m.paramY } := by
  delta shiftBKPMode; rfl
/-- Discrete lattice shift mapped across a list of BKP modes (`\label{shifts}`). -/
def shiftBKPModes (p : K) (ms : List (BKPMode K)) : List (BKPMode K) := ms.map (shiftBKPMode p)
theorem shiftBKPModes_def (p : K) (ms : List (BKPMode K)) :
    shiftBKPModes p ms = ms.map (shiftBKPMode p) := by delta shiftBKPModes; rfl
/-- Discrete lattice shift mapped across an indexed family of BKP modes (`\label{shifts}`). -/
def shiftBKPModesFin {g : ℕ} (p : K) (modes : Fin g → BKPMode K) : Fin g → BKPMode K :=
  fun i ↦ shiftBKPMode p (modes i)
theorem shiftBKPModesFin_def {g : ℕ} (p : K) (modes : Fin g → BKPMode K) :
    shiftBKPModesFin p modes = fun i ↦ shiftBKPMode p (modes i) := by delta shiftBKPModesFin; rfl
theorem shiftBKPModes_comm (p q : K) (ms : List (BKPMode K)) :
    shiftBKPModes p (shiftBKPModes q ms) = shiftBKPModes q (shiftBKPModes p ms) := by
  simp only [shiftBKPModes_def, List.map_map]; refine List.map_congr_left fun m _ ↦ ?_
  ext <;> simp [shiftBKPMode_def]; ring

/-- Discrete lattice shift on a single KdV mode: `F ↦ F E(x, p) ^ 2`. -/
def shiftKDVMode (p : K) (m : KDVMode K) : KDVMode K :=
  { m with amp := m.amp * (cayleyE m.paramX p) ^ 2 }
theorem shiftKDVMode_def (p : K) (m : KDVMode K) :
    shiftKDVMode p m = { m with amp := m.amp * (cayleyE m.paramX p) ^ 2 } := by
  delta shiftKDVMode; rfl
/-- Discrete lattice shift mapped across a list of KdV modes. -/
def shiftKDVModes (p : K) (ms : List (KDVMode K)) : List (KDVMode K) := ms.map (shiftKDVMode p)
theorem shiftKDVModes_def (p : K) (ms : List (KDVMode K)) :
    shiftKDVModes p ms = ms.map (shiftKDVMode p) := by delta shiftKDVModes; rfl
/-- Discrete lattice shift mapped across an indexed family of KdV modes. -/
def shiftKDVModesFin {g : ℕ} (p : K) (modes : Fin g → KDVMode K) : Fin g → KDVMode K :=
  fun i ↦ shiftKDVMode p (modes i)
theorem shiftKDVModesFin_def {g : ℕ} (p : K) (modes : Fin g → KDVMode K) :
    shiftKDVModesFin p modes = fun i ↦ shiftKDVMode p (modes i) := by delta shiftKDVModesFin; rfl
theorem shiftKDVModes_comm (p q : K) (ms : List (KDVMode K)) :
    shiftKDVModes p (shiftKDVModes q ms) = shiftKDVModes q (shiftKDVModes p ms) := by
  simp only [shiftKDVModes_def, List.map_map]; refine List.map_congr_left fun m _ ↦ ?_
  ext <;> simp [shiftKDVMode_def]; ring

theorem kdvToAKPMode_shiftKDVMode {p : K} {m : KDVMode K}
    (hsub : m.paramX - p ≠ 0) (hadd : m.paramX + p ≠ 0) :
    kdvToAKPMode (shiftKDVMode p m) = shiftAKPMode p (kdvToAKPMode m) := by
  simp only [kdvToAKPMode_def, shiftKDVMode_def, shiftAKPMode_def]
  rw [solitonShiftOmega_kdv hsub hadd]

end KDVAndShifts

end Papers.arxiv_2303_17726
