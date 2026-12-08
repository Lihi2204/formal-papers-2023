module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.ExtendedNullstellensatz
public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.FregeModP
public import Papers.arxiv_2301_10617.FregeConnectiveFlattening
public import Papers.arxiv_2301_10617.FregeFormulaEncoding
public import Papers.arxiv_2301_10617.FregeFrobeniusSteps
public import Papers.arxiv_2301_10617.FregeTranslation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 3): Bounded-Degree Nullstellensatz Derivations for $\mathrm{MOD}_p$ Axioms

This module proves the bounded-degree `InNSIdeal` congruence rules for flattened $\vee$ and
$\wedge$ gates (`inNSIdeal_or_congr`, `inNSIdeal_and_congr`) and uses them to derive the
inductive biconditional $\mathrm{MOD}_{p, i}$ axiom schema `(c)` in bounded-degree Extended
Nullstellensatz (`inNSIdeal_mod_axiom_line`) for Theorem 5.2 (`(BIKPRS, Thm. 6.7(1))`).

## Main declarations

- `Papers.arxiv_2301_10617.inNSIdeal_or_congr`,
  `Papers.arxiv_2301_10617.inNSIdeal_and_congr`: bounded-degree congruence rules for binary
  disjunctions and conjunctions modulo `InNSIdeal`.
- `Papers.arxiv_2301_10617.inNSIdeal_mod_axiom_line`: bounded-degree `InNSIdeal` derivation
  for the inductive $\mathrm{MOD}_{p, i}$ biconditional axiom schema.

## Source correspondence

- `main.tex` (Section 5, lines 819–826 & 852–885): bounded-degree
  polynomial simulation of the inductive biconditional $\mathrm{MOD}_{p, i}$ axiom `(c)`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2301_10617

open ProofComplexity
open scoped BigOperators

private lemma totalDegree_pow_le' {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (k : ℕ) : (f ^ k).totalDegree ≤ k * f.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih le_rfl)

private lemma inNSIdeal_of_sub_eq {p h N D : ℕ} {σ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))}
    {levels : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h))}
    {P Q R : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)}
    (hP : InNSIdeal F levels D P) (hQ : InNSIdeal F levels D Q) (heq : P - Q = R) :
    InNSIdeal F levels D R := by
  rw [← heq]
  exact (InNSIdeal.sub hP hQ).mono (by simp)

/-- Bounded-degree `InNSIdeal` congruence for flattened disjunction `a.or b`: if `formulaPoly a`
and `formulaPoly b` agree with polynomials `P` and `Q` modulo the ideal up to degree `D`, then
`formulaPoly (a.or b)` agrees with `P + Q - P * Q` up to degree `D + max B deg(Q)`. -/
public theorem inNSIdeal_or_congr {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    {F : Finset (MvPolynomial σ (ZMod p))}
    {F_vars : Finset σ} {SubList : List (ModPFormula p σ)}
    {idxOf : ModPFormula p σ → Fin N}
    {levels : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h))}
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hdeg_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList →
        (formulaPoly (h := h) F_vars idxOf ψ).totalDegree ≤ transDegBound p h ψ.depth)
    (hor_fp : ∀ (a b : ModPFormula p σ),
      a.or b ∈ SubList → (a.or b).depth ≤ ℓ →
        InNSIdeal F levels (4 * transDegBound p h ℓ)
          (formulaPoly (h := h) F_vars idxOf (a.or b) -
            (formulaPoly (h := h) F_vars idxOf a + formulaPoly (h := h) F_vars idxOf b -
              formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b)))
    {a b : ModPFormula p σ}
    {P Q : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)} {D dQ : ℕ}
    (hsub : a.or b ∈ SubList) (hd : (a.or b).depth ≤ ℓ)
    (hP : InNSIdeal F levels D (formulaPoly (h := h) F_vars idxOf a - P))
    (hQ : InNSIdeal F levels D (formulaPoly (h := h) F_vars idxOf b - Q))
    (hdegQ : Q.totalDegree ≤ dQ) (h4BD : 4 * transDegBound p h ℓ ≤ D) :
    InNSIdeal F levels (D + max (transDegBound p h ℓ) dQ)
      (formulaPoly (h := h) F_vars idxOf (a.or b) - (P + Q - P * Q)) := by
  let B := transDegBound p h ℓ
  have h_or_sub : ∀ ψ : ModPFormula p σ, ψ.depth ≤ ψ.orSubdepth + 1 := fun ψ ↦ by
    cases ψ <;> simp
  have h1d : a.depth ≤ ℓ := by
    have := h_or_sub a
    have : (a.or b).depth = max a.orSubdepth b.orSubdepth + 1 := rfl
    omega
  have h2d : b.depth ≤ ℓ := by
    have := h_or_sub b
    have : (a.or b).depth = max a.orSubdepth b.orSubdepth + 1 := rfl
    omega
  have ha_sub : a ∈ SubList := hsub_closed hsub (by
    simp [mem_subformulas_self])
  have hb_sub : b ∈ SubList := hsub_closed hsub (by
    simp [mem_subformulas_self])
  have hflat := hor_fp a b hsub hd
  have hfa_deg : (formulaPoly (h := h) F_vars idxOf a).totalDegree ≤ B :=
    (hdeg_fp _ a le_rfl ha_sub).trans (transDegBound_mono h1d)
  have h1Q_deg : (1 - Q).totalDegree ≤ dQ :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hdegQ)
  have h1fa_deg : (1 - formulaPoly (h := h) F_vars idxOf a).totalDegree ≤ B :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hfa_deg)
  have hid : formulaPoly (h := h) F_vars idxOf (a.or b) - (P + Q - P * Q) =
      (formulaPoly (h := h) F_vars idxOf (a.or b) -
        (formulaPoly (h := h) F_vars idxOf a + formulaPoly (h := h) F_vars idxOf b -
          formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b)) +
      (1 - Q) * (formulaPoly (h := h) F_vars idxOf a - P) +
      (1 - formulaPoly (h := h) F_vars idxOf a) *
        (formulaPoly (h := h) F_vars idxOf b - Q) := by ring
  rw [hid]
  have h1 : InNSIdeal F levels (D + max B dQ)
      (formulaPoly (h := h) F_vars idxOf (a.or b) -
        (formulaPoly (h := h) F_vars idxOf a + formulaPoly (h := h) F_vars idxOf b -
          formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b)) :=
    hflat.mono (by omega)
  have h2 : InNSIdeal F levels (D + max B dQ)
      ((1 - Q) * (formulaPoly (h := h) F_vars idxOf a - P)) :=
    (InNSIdeal.mul_left (1 - Q) hP).mono (by omega)
  have h3 : InNSIdeal F levels (D + max B dQ)
      ((1 - formulaPoly (h := h) F_vars idxOf a) *
        (formulaPoly (h := h) F_vars idxOf b - Q)) :=
    (InNSIdeal.mul_left (1 - formulaPoly (h := h) F_vars idxOf a) hQ).mono (by omega)
  simpa [max_self] using InNSIdeal.add (InNSIdeal.add h1 h2) h3

/-- Bounded-degree `InNSIdeal` congruence for flattened conjunction `a.and b`: if `formulaPoly a`
and `formulaPoly b` agree with polynomials `P` and `Q` modulo the ideal up to degree `D`, then
`formulaPoly (a.and b)` agrees with `P * Q` up to degree `D + max B deg(Q)`. -/
public theorem inNSIdeal_and_congr {p ℓ h N : ℕ} {σ : Type*} [DecidableEq σ]
    {F : Finset (MvPolynomial σ (ZMod p))}
    {F_vars : Finset σ} {SubList : List (ModPFormula p σ)}
    {idxOf : ModPFormula p σ → Fin N}
    {levels : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h))}
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hdeg_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList →
        (formulaPoly (h := h) F_vars idxOf ψ).totalDegree ≤ transDegBound p h ψ.depth)
    (hand_fp : ∀ (a b : ModPFormula p σ),
      a.and b ∈ SubList → (a.and b).depth ≤ ℓ →
        InNSIdeal F levels (4 * transDegBound p h ℓ)
          (formulaPoly (h := h) F_vars idxOf (a.and b) -
            formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b))
    {a b : ModPFormula p σ}
    {P Q : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p)} {D dQ : ℕ}
    (hsub : a.and b ∈ SubList) (hd : (a.and b).depth ≤ ℓ)
    (hP : InNSIdeal F levels D (formulaPoly (h := h) F_vars idxOf a - P))
    (hQ : InNSIdeal F levels D (formulaPoly (h := h) F_vars idxOf b - Q))
    (hdegQ : Q.totalDegree ≤ dQ) (h4BD : 4 * transDegBound p h ℓ ≤ D) :
    InNSIdeal F levels (D + max (transDegBound p h ℓ) dQ)
      (formulaPoly (h := h) F_vars idxOf (a.and b) - P * Q) := by
  let B := transDegBound p h ℓ
  have h_and_sub : ∀ ψ : ModPFormula p σ, ψ.depth ≤ ψ.andSubdepth + 1 := fun ψ ↦ by
    cases ψ <;> simp
  have h1d : a.depth ≤ ℓ := by
    have := h_and_sub a
    have : (a.and b).depth = max a.andSubdepth b.andSubdepth + 1 := rfl
    omega
  have h2d : b.depth ≤ ℓ := by
    have := h_and_sub b
    have : (a.and b).depth = max a.andSubdepth b.andSubdepth + 1 := rfl
    omega
  have ha_sub : a ∈ SubList := hsub_closed hsub (by
    simp [mem_subformulas_self])
  have hb_sub : b ∈ SubList := hsub_closed hsub (by
    simp [mem_subformulas_self])
  have hflat := hand_fp a b hsub hd
  have hfa_deg : (formulaPoly (h := h) F_vars idxOf a).totalDegree ≤ B :=
    (hdeg_fp _ a le_rfl ha_sub).trans (transDegBound_mono h1d)
  have hid : formulaPoly (h := h) F_vars idxOf (a.and b) - P * Q =
      (formulaPoly (h := h) F_vars idxOf (a.and b) -
        formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b) +
      Q * (formulaPoly (h := h) F_vars idxOf a - P) +
      formulaPoly (h := h) F_vars idxOf a * (formulaPoly (h := h) F_vars idxOf b - Q) := by ring
  rw [hid]
  have h1 : InNSIdeal F levels (D + max B dQ)
      (formulaPoly (h := h) F_vars idxOf (a.and b) -
        formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b) :=
    hflat.mono (by omega)
  have h2 : InNSIdeal F levels (D + max B dQ)
      (Q * (formulaPoly (h := h) F_vars idxOf a - P)) :=
    (InNSIdeal.mul_left Q hP).mono (by omega)
  have h3 : InNSIdeal F levels (D + max B dQ)
      (formulaPoly (h := h) F_vars idxOf a * (formulaPoly (h := h) F_vars idxOf b - Q)) :=
    (InNSIdeal.mul_left (formulaPoly (h := h) F_vars idxOf a) hQ).mono (by omega)
  simpa [max_self] using InNSIdeal.add (InNSIdeal.add h1 h2) h3

/-- Bounded-degree `InNSIdeal` derivation of `1 - formulaPoly φ` when `φ` is the inductive
biconditional $\mathrm{MOD}_{p, i}$ axiom schema `(c)` in `ProofComplexity.IsModPAxiom`. -/
public theorem inNSIdeal_mod_axiom_line {p ℓ h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F : Finset (MvPolynomial σ (ZMod p)))
    (F_vars : Finset σ)
    (SubList : List (ModPFormula p σ))
    (idxOf : ModPFormula p σ → Fin N)
    (levels : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h)))
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hdeg_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList →
        (formulaPoly (h := h) F_vars idxOf ψ).totalDegree ≤ transDegBound p h ψ.depth)
    (hbool_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList → ψ.depth ≤ ℓ →
        InNSIdeal F levels (2 * transDegBound p h ℓ)
          (formulaPoly (h := h) F_vars idxOf ψ ^ 2 - formulaPoly (h := h) F_vars idxOf ψ))
    (hor_fp : ∀ (a b : ModPFormula p σ),
      a.or b ∈ SubList → (a.or b).depth ≤ ℓ →
        InNSIdeal F levels (4 * transDegBound p h ℓ)
          (formulaPoly (h := h) F_vars idxOf (a.or b) -
            (formulaPoly (h := h) F_vars idxOf a + formulaPoly (h := h) F_vars idxOf b -
              formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b)))
    (hand_fp : ∀ (a b : ModPFormula p σ),
      a.and b ∈ SubList → (a.and b).depth ≤ ℓ →
        InNSIdeal F levels (4 * transDegBound p h ℓ)
          (formulaPoly (h := h) F_vars idxOf (a.and b) -
            formulaPoly (h := h) F_vars idxOf a * formulaPoly (h := h) F_vars idxOf b))
    (d_F k K : ℕ) {φ : ModPFormula p σ}
    (hφ_sub : φ ∈ SubList) (hφ_d : φ.depth ≤ ℓ)
    {i : ZMod p} {Γ : List (ModPFormula p σ)} {ψ : ModPFormula p σ}
    (hform :
      φ = (ModPFormula.mod i (Γ ++ [ψ])).iff
            (((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ))) :
    InNSIdeal F levels
      ((d_F + 8 * p + (k + 1) * (3 * K + 4)) * transDegBound p h ℓ)
      (1 - formulaPoly (h := h) F_vars idxOf φ) := by
  have hp : p.Prime := Fact.out
  let B := transDegBound p h ℓ
  let D_k := (d_F + 8 * p + (k + 1) * (3 * K + 4)) * B
  have h1B : 1 ≤ B := transDegBound_pos p h ℓ
  let τ := Fin N × Fin h × Fin N
  have hor_sub_l : ∀ {a b : ModPFormula p σ}, a.or b ∈ SubList → a ∈ SubList := fun h ↦
    hsub_closed h (by simp [mem_subformulas_self])
  have hor_sub_r : ∀ {a b : ModPFormula p σ}, a.or b ∈ SubList → b ∈ SubList := fun h ↦
    hsub_closed h (by simp [mem_subformulas_self])
  have hand_sub_l : ∀ {a b : ModPFormula p σ}, a.and b ∈ SubList → a ∈ SubList := fun h ↦
    hsub_closed h (by simp [mem_subformulas_self])
  have hand_sub_r : ∀ {a b : ModPFormula p σ}, a.and b ∈ SubList → b ∈ SubList := fun h ↦
    hsub_closed h (by simp [mem_subformulas_self])
  have hneg_sub : ∀ {a : ModPFormula p σ}, a.neg ∈ SubList → a ∈ SubList := fun h ↦
    hsub_closed h (by simp [mem_subformulas_self])
  have hmod_sub : ModPFormula.mod i (Γ ++ [ψ]) ∈ SubList := by
    rw [hform] at hφ_sub; exact hneg_sub (hor_sub_l (hand_sub_l hφ_sub))
  have hmod_d : (ModPFormula.mod i (Γ ++ [ψ])).depth ≤ ℓ := by
    rw [hform] at hφ_d
    simp only [ModPFormula.iff_def, ModPFormula.imp_def, ModPFormula.depth_and,
      ModPFormula.andSubdepth_or] at hφ_d
    have hj_le :
        ((((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ)).neg.or
          (ModPFormula.mod i (Γ ++ [ψ]))).depth + 1 ≤ ℓ := by omega
    simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_mod] at hj_le; omega
  have hΓ_sub : ∀ χ ∈ Γ, χ ∈ SubList := fun χ hχ ↦ hsub_closed hmod_sub (by
    simp [mem_subformulasList_of_mem (List.mem_append_left _ hχ) χ
      (mem_subformulas_self χ)])
  have hψ_sub : ψ ∈ SubList := hsub_closed hmod_sub (by
    simp [mem_subformulasList_of_mem (List.mem_append_right _ List.mem_cons_self) ψ
      (mem_subformulas_self ψ)])
  have hΓ_d : ∀ χ ∈ Γ, χ.depth ≤ ℓ := fun χ hχ ↦ by
    rw [ModPFormula.depth_mod, ModPFormula.depthList_append] at hmod_d
    have := ModPFormula.depthList_le_iff.mp (le_rfl : ModPFormula.depthList Γ ≤ _) χ hχ
    omega
  have hψ_d : ψ.depth ≤ ℓ := by
    rw [ModPFormula.depth_mod, ModPFormula.depthList_append] at hmod_d
    simp at hmod_d; omega
  let S_Γ := (Γ.map (formulaPoly (h := h) F_vars idxOf)).sum
  let u_ψ := formulaPoly (h := h) F_vars idxOf ψ
  have hS_deg : S_Γ.totalDegree ≤ B := by
    have hS_deg_aux : ∀ l : List (ModPFormula p σ),
        (∀ χ ∈ l, χ ∈ SubList) → (∀ χ ∈ l, χ.depth ≤ ℓ) →
        ((l.map (formulaPoly (h := h) F_vars idxOf)).sum).totalDegree ≤ B := by
      intro l; induction l with
      | nil => intros; simp
      | cons c cs ihcs =>
        intro hsub_l hd_l
        simp only [List.map_cons, List.sum_cons]
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((hdeg_fp _ c le_rfl (hsub_l c List.mem_cons_self)).trans
            (transDegBound_mono (hd_l c List.mem_cons_self)))
          (ihcs (fun x hx ↦ hsub_l x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hd_l x (List.mem_cons_of_mem _ hx))))
    exact hS_deg_aux Γ hΓ_sub hΓ_d
  have hu_deg : u_ψ.totalDegree ≤ B :=
    (hdeg_fp _ ψ le_rfl hψ_sub).trans (transDegBound_mono hψ_d)
  have hS_frob : InNSIdeal F levels (p * max 1 B) (S_Γ ^ p - S_Γ) := by
    have hfrob0 := inNSIdeal_frob_of_bool_sum (F := F) (levels := levels) (d_u := B)
      (Γ.map (formulaPoly (h := h) F_vars idxOf))
      (fun f hf ↦ by
        obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hf
        exact (hdeg_fp _ χ le_rfl (hΓ_sub χ hχ)).trans (transDegBound_mono (hΓ_d χ hχ)))
      (fun f hf ↦ by
        obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hf
        exact hbool_fp _ χ le_rfl (hΓ_sub χ hχ) (hΓ_d χ hχ)) 0
    simpa [S_Γ] using hfrob0
  have hu_bool := hbool_fp _ ψ le_rfl hψ_sub hψ_d
  obtain ⟨_, _, hiff_in, _⟩ :=
    inNSIdeal_mod_axiom_step S_Γ u_ψ i hS_deg hu_deg hS_frob hu_bool
  have h6pB : 6 * p * max 1 (max B B) ≤ D_k := by
    rw [max_self, max_eq_right h1B]; dsimp only [D_k]
    exact Nat.mul_le_mul_right B (by omega)
  let P₀ : MvPolynomial (σ ⊕ τ) (ZMod p) := 1 - (S_Γ + u_ψ - MvPolynomial.C i) ^ (p - 1)
  let P₁ : MvPolynomial (σ ⊕ τ) (ZMod p) := 1 - (S_Γ - MvPolynomial.C i) ^ (p - 1)
  let P₃ : MvPolynomial (σ ⊕ τ) (ZMod p) := 1 - (S_Γ + 1 - MvPolynomial.C i) ^ (p - 1)
  have hP₀ : formulaPoly F_vars idxOf (ModPFormula.mod i (Γ ++ [ψ])) - P₀ = 0 := by
    simp [P₀, S_Γ, u_ψ]
  have hP₁ : formulaPoly F_vars idxOf (ModPFormula.mod i Γ) - P₁ = 0 := by
    simp [P₁, S_Γ]
  have hP₃ : formulaPoly F_vars idxOf (ModPFormula.mod (i - 1) Γ) - P₃ = 0 := by
    simp [P₃, S_Γ]; ring
  have hneg_congr : ∀ {a : ModPFormula p σ} {P : MvPolynomial (σ ⊕ τ) (ZMod p)} {D : ℕ},
      InNSIdeal F levels D (formulaPoly F_vars idxOf a - P) →
      InNSIdeal F levels D (formulaPoly F_vars idxOf a.neg - (1 - P)) := by
    intro a P D hP
    rw [show formulaPoly F_vars idxOf a.neg - (1 - P) =
      -(formulaPoly F_vars idxOf a - P) by simp]
    exact hP.neg
  have hdeg_lin : ∀ c : ZMod p, (S_Γ + c • u_ψ - MvPolynomial.C i).totalDegree ≤ B := by
    intro c
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hS_deg ?_)
    exact (MvPolynomial.totalDegree_smul_le _ _).trans hu_deg
  have hdP₀ : P₀.totalDegree ≤ (p - 1) * B :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
      ((totalDegree_pow_le' _ _).trans (Nat.mul_le_mul_left _
        (by simpa [one_smul] using hdeg_lin 1))))
  have hd1u : (1 - u_ψ).totalDegree ≤ B :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hu_deg)
  have hdpB : (p - 1) * B ≤ p * B := Nat.mul_le_mul_right B (by omega)
  have hpb : (p - 1) * B + B = p * B := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left B hp.pos)]
  have hd_p1u : (P₁ * (1 - u_ψ)).totalDegree ≤ p * B :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have hP₁_deg : P₁.totalDegree ≤ (p - 1) * B :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          ((totalDegree_pow_le' _ _).trans (Nat.mul_le_mul_left _
            (by simpa [zero_smul, add_zero] using hdeg_lin 0))))
      linarith [hP₁_deg, hd1u, hpb])
  have hd_p3u : (P₃ * u_ψ).totalDegree ≤ p * B :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have hP₃_deg : P₃.totalDegree ≤ (p - 1) * B :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          ((totalDegree_pow_le' _ _).trans (Nat.mul_le_mul_left _
            ((MvPolynomial.totalDegree_sub _ _).trans (max_le
              ((MvPolynomial.totalDegree_add _ _).trans (max_le hS_deg (by simp)))
              (by simp))))))
      linarith [hP₃_deg, hu_deg, hpb])
  subst hform
  let A := ModPFormula.mod i (Γ ++ [ψ])
  let B₁ := (ModPFormula.mod i Γ).and ψ.neg
  let B₂ := (ModPFormula.mod (i - 1) Γ).and ψ
  let B_sub := B₁.or B₂
  have hsub_imp1 : A.neg.or B_sub ∈ SubList := hand_sub_l hφ_sub
  have hsub_imp2 : B_sub.neg.or A ∈ SubList := hand_sub_r hφ_sub
  have hsub_Bsub : B_sub ∈ SubList := hor_sub_r hsub_imp1
  have hd_imp1 : (A.neg.or B_sub).depth ≤ ℓ := by
    have hd0 : (A.iff B_sub).depth ≤ ℓ := hφ_d
    change max (A.neg.or B_sub).depth (B_sub.neg.or A).depth + 1 ≤ ℓ at hd0
    omega
  have hd_imp2 : (B_sub.neg.or A).depth ≤ ℓ := by
    have hd0 : (A.iff B_sub).depth ≤ ℓ := hφ_d
    change max (A.neg.or B_sub).depth (B_sub.neg.or A).depth + 1 ≤ ℓ at hd0
    omega
  have hd_Bsub : B_sub.depth ≤ ℓ := by
    have hd1 : (A.neg.or B_sub).depth ≤ ℓ := hd_imp1
    change max A.neg.orSubdepth B_sub.orSubdepth + 1 ≤ ℓ at hd1
    change B_sub.orSubdepth + 1 ≤ ℓ
    omega
  have hd_B₁ : B₁.depth ≤ ℓ := by
    have hd0 : B_sub.depth ≤ ℓ := hd_Bsub
    change max B₁.depth B₂.depth + 1 ≤ ℓ at hd0
    omega
  have hd_B₂ : B₂.depth ≤ ℓ := by
    have hd0 : B_sub.depth ≤ ℓ := hd_Bsub
    change max B₁.depth B₂.depth + 1 ≤ ℓ at hd0
    omega
  have ha1 : InNSIdeal F levels (5 * B)
      (formulaPoly F_vars idxOf B₁ - P₁ * (1 - u_ψ)) :=
    (inNSIdeal_and_congr (@hsub_closed) hdeg_fp hand_fp (hor_sub_l hsub_Bsub) hd_B₁
      (by rw [hP₁]; exact InNSIdeal.zero (4 * B))
      (hneg_congr (by rw [sub_self]; exact InNSIdeal.zero (4 * B))) hd1u le_rfl).mono
      (by have : max B B = B := max_self B; omega)
  have ha2 : InNSIdeal F levels (5 * B)
      (formulaPoly F_vars idxOf B₂ - P₃ * u_ψ) :=
    (inNSIdeal_and_congr (@hsub_closed) hdeg_fp hand_fp (hor_sub_r hsub_Bsub) hd_B₂
      (by rw [hP₃]; exact InNSIdeal.zero (4 * B))
      (by rw [sub_self]; exact InNSIdeal.zero (4 * B)) hu_deg le_rfl).mono
      (by have : max B B = B := max_self B; omega)
  let Q_sub := P₁ * (1 - u_ψ) + P₃ * u_ψ - P₁ * (1 - u_ψ) * (P₃ * u_ψ)
  have h4_le_p5 : 4 * B ≤ (p + 5) * B := Nat.mul_le_mul_right B (by omega)
  have hqsub : InNSIdeal F levels ((p + 5) * B)
      (formulaPoly F_vars idxOf B_sub - Q_sub) :=
    (inNSIdeal_or_congr (@hsub_closed) hdeg_fp hor_fp hsub_Bsub hd_Bsub
      ha1 ha2 hd_p3u (Nat.mul_le_mul_right B (by omega))).mono (by
        have hle : max B (p * B) ≤ p * B := max_le (Nat.le_mul_of_pos_left B hp.pos) le_rfl
        have hadd : (p + 5) * B = 5 * B + p * B := by ring
        omega)
  have hd_qsub : Q_sub.totalDegree ≤ 2 * p * B :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        (hd_p1u.trans (Nat.mul_le_mul_right B (by omega)))
        (hd_p3u.trans (Nat.mul_le_mul_right B (by omega)))))
      ((MvPolynomial.totalDegree_mul _ _).trans (by
        have hadd : p * B + p * B = 2 * p * B := by ring
        omega)))
  have hP₀_neg : InNSIdeal F levels ((p + 5) * B)
      (formulaPoly F_vars idxOf A.neg - (1 - P₀)) :=
    (hneg_congr (by rw [hP₀]; exact InNSIdeal.zero (4 * B))).mono h4_le_p5
  have himp1 : InNSIdeal F levels ((3 * p + 5) * B)
      (formulaPoly F_vars idxOf (A.neg.or B_sub) -
        ((1 - P₀) + Q_sub - (1 - P₀) * Q_sub)) :=
    (inNSIdeal_or_congr (@hsub_closed) hdeg_fp hor_fp hsub_imp1 hd_imp1
      hP₀_neg hqsub hd_qsub h4_le_p5).mono (by
        have hp2 : 2 ≤ p := hp.two_le
        have hle : max B (2 * p * B) ≤ 2 * p * B :=
          max_le (Nat.le_mul_of_pos_left B (by omega)) le_rfl
        have hadd : (p + 5) * B + 2 * p * B = (3 * p + 5) * B := by ring
        calc (p + 5) * B + max B (2 * p * B) ≤ (p + 5) * B + 2 * p * B :=
              Nat.add_le_add_left hle _
          _ = (3 * p + 5) * B := hadd)
  have hP₀_pos : InNSIdeal F levels ((p + 5) * B)
      (formulaPoly F_vars idxOf A - P₀) := by
    rw [hP₀]; exact InNSIdeal.zero ((p + 5) * B)
  have himp2 : InNSIdeal F levels ((2 * p + 5) * B)
      (formulaPoly F_vars idxOf (B_sub.neg.or A) -
        ((1 - Q_sub) + P₀ - (1 - Q_sub) * P₀)) :=
    (inNSIdeal_or_congr (@hsub_closed) hdeg_fp hor_fp hsub_imp2 hd_imp2
      (hneg_congr hqsub) hP₀_pos hdP₀ h4_le_p5).mono (by
        have hle : max B ((p - 1) * B) ≤ p * B :=
          max_le (Nat.le_mul_of_pos_left B hp.pos) hdpB
        have hadd : (2 * p + 5) * B = (p + 5) * B + p * B := by ring
        omega)
  have hd_qiff : ((1 - Q_sub) + P₀ - (1 - Q_sub) * P₀).totalDegree ≤ 3 * p * B :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          (hd_qsub.trans (Nat.mul_le_mul_right B (by omega)))))
        (hdP₀.trans (Nat.mul_le_mul_right B (by omega)))))
      ((MvPolynomial.totalDegree_mul _ _).trans (by
        have h1 : (1 - Q_sub).totalDegree ≤ 2 * p * B :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hd_qsub)
        have h2 : P₀.totalDegree ≤ p * B := hdP₀.trans hdpB
        have hadd : 2 * p * B + p * B = 3 * p * B := by ring
        omega)))
  have hiff_diff : InNSIdeal F levels D_k
      (formulaPoly F_vars idxOf (A.iff B_sub) -
        (((1 - P₀) + Q_sub - (1 - P₀) * Q_sub) *
          ((1 - Q_sub) + P₀ - (1 - Q_sub) * P₀))) :=
    (inNSIdeal_and_congr (@hsub_closed) hdeg_fp hand_fp hφ_sub hφ_d
      himp1 (himp2.mono (Nat.mul_le_mul_right B (by omega)))
      hd_qiff (Nat.mul_le_mul_right B (by omega))).mono (by
        have hp2 : 2 ≤ p := hp.two_le
        have hle : max B (3 * p * B) ≤ 3 * p * B :=
          max_le (Nat.le_mul_of_pos_left B (by omega)) le_rfl
        have hadd : (3 * p + 5) * B + 3 * p * B = (6 * p + 5) * B := by ring
        have hdk : (6 * p + 5) * B ≤ D_k := by
          dsimp only [D_k]
          have hk : 4 ≤ (k + 1) * (3 * K + 4) := by
            have h4 : 4 ≤ 3 * K + 4 := Nat.le_add_left 4 (3 * K)
            exact Nat.mul_le_mul (Nat.succ_pos k) h4
          exact Nat.mul_le_mul_right B (by omega)
        calc (3 * p + 5) * B + max B (3 * p * B) ≤ (3 * p + 5) * B + 3 * p * B :=
              Nat.add_le_add_left hle _
          _ = (6 * p + 5) * B := hadd
          _ ≤ D_k := hdk)
  exact inNSIdeal_of_sub_eq (hiff_in.mono h6pB) hiff_diff (by
    dsimp only [P₀, P₁, P₃, u_ψ]; ring)

end Papers.arxiv_2301_10617
