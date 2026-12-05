module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04983.JuntaTesting

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Degree-Adapted Bases and Exact Degree on Balanced Grids (`arXiv:2305.04983`, Section 4.1–4.2)

This module formalizes Lemma 4.2 (`lemma_4_2_degree_adapted_basis`) and Claim 4.5
(`card_balancedSet_cube_gt`, `claim_4_5_goodmufinal`) of Prashanth Amireddy, Srikanth Srinivasan,
and Madhu Sudan, *"Low-Degree Testing Over Grids"* (`arXiv:2305.04983`), strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.QueryComplexity
open scoped BigOperators

namespace Papers.arxiv_2305_04983

/-! ### 1. Lemma 4.2 (`lem:basis`): Subspace-Adapted Basis on Finite Domains -/

/-- Elementary subspace-adapted basis construction on `Fin M → F` over any field `F`: for any
`F`-linear subspace `V ⊆ (Fin M → F)`, constructs basis vectors `m : Fin M → (Fin M → F)` and
additive coordinate maps `coord : Fin M → ((Fin M → F) →+ F)` such that every `u` expands uniquely
as `∑ r, coord r u • m r` and `u ∈ V ↔ ∀ r, coord r u = 0 ∨ m r ∈ V`. -/
private lemma exists_subspace_adapted_basis_fin {F : Type*} [Field F] :
    ∀ (M : ℕ) (V : Set (Fin M → F)),
      (0 : Fin M → F) ∈ V →
      (∀ u₁ ∈ V, ∀ u₂ ∈ V, u₁ + u₂ ∈ V) →
      (∀ (c : F) {u}, u ∈ V → c • u ∈ V) →
      ∃ (m : Fin M → Fin M → F) (coord : Fin M → (Fin M → F) →+ F),
        (∀ u : Fin M → F, u = ∑ r : Fin M, coord r u • m r) ∧
        (∀ c : Fin M → F, ∑ r : Fin M, c r • m r = 0 → c = 0) ∧
        (∀ u : Fin M → F, u ∈ V ↔ ∀ r : Fin M, coord r u = 0 ∨ m r ∈ V)
  | 0, V, h0, _, _ =>
      ⟨Fin.elim0, Fin.elim0,
        fun u ↦ by ext i; exact Fin.elim0 i,
        fun c _ ↦ by ext i; exact Fin.elim0 i,
        fun u ↦ by
          have hu0 : u = 0 := by ext i; exact Fin.elim0 i
          subst hu0
          exact ⟨fun _ r ↦ Fin.elim0 r, fun _ ↦ h0⟩⟩
  | M + 1, V, h0, hadd, hsmul => by
      let V' : Set (Fin M → F) := {w | Fin.cons 0 w ∈ V}
      have h0' : (0 : Fin M → F) ∈ V' := by
        change Fin.cons 0 (0 : Fin M → F) ∈ V
        have : (Fin.cons (0 : F) (0 : Fin M → F) : Fin (M + 1) → F) = 0 := by
          ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rwa [this]
      have hadd' : ∀ w₁ ∈ V', ∀ w₂ ∈ V', w₁ + w₂ ∈ V' := by
        intro w₁ hw₁ w₂ hw₂
        change Fin.cons 0 (w₁ + w₂) ∈ V
        have : (Fin.cons (0 : F) (w₁ + w₂) : Fin (M + 1) → F) =
            Fin.cons (α := fun _ ↦ F) 0 w₁ + Fin.cons (α := fun _ ↦ F) 0 w₂ := by
          ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
        rw [this]
        exact hadd _ hw₁ _ hw₂
      have hsmul' : ∀ (c : F) {w}, w ∈ V' → c • w ∈ V' := by
        intro c w hw
        change Fin.cons 0 (c • w) ∈ V
        have : (Fin.cons (0 : F) (c • w) : Fin (M + 1) → F) =
            c • Fin.cons (α := fun _ ↦ F) 0 w := by
          ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
        rw [this]
        exact hsmul c hw
      obtain ⟨m', coord', hexp', hind', hmem'⟩ :=
        exists_subspace_adapted_basis_fin M V' h0' hadd' hsmul'
      by_cases hall0 : ∀ v ∈ V, v 0 = 0
      · let m : Fin (M + 1) → Fin (M + 1) → F :=
          Fin.cons (Fin.cons 1 0) (fun r ↦ Fin.cons 0 (m' r))
        let coord : Fin (M + 1) → (Fin (M + 1) → F) →+ F :=
          Fin.cons
            (AddMonoidHom.mk' (fun u ↦ u 0) (fun _ _ ↦ rfl))
            (fun r ↦ AddMonoidHom.mk' (fun u ↦ coord' r (fun i ↦ u i.succ))
              (fun u₁ u₂ ↦ by
                have : (fun i : Fin M ↦ (u₁ + u₂) i.succ) =
                    (fun i ↦ u₁ i.succ) + (fun i ↦ u₂ i.succ) := rfl
                rw [this, map_add]))
        refine ⟨m, coord, fun u ↦ ?_, fun c hc ↦ ?_, fun u ↦ ?_⟩
        · ext idx
          rw [Fin.sum_univ_succ]
          refine Fin.cases ?_ (fun i ↦ ?_) idx
          · simp [m, coord, Finset.sum_apply]
          · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, m, coord,
              Fin.cons_zero, Fin.cons_succ, AddMonoidHom.mk'_apply, Pi.zero_apply, smul_zero,
              zero_add]
            simpa [Finset.sum_apply] using congrFun (hexp' (fun j ↦ u j.succ)) i
        · have hc0 : c 0 = 0 := by
            have h0_idx := congrFun hc 0
            rw [Fin.sum_univ_succ] at h0_idx
            simpa [m, Finset.sum_apply] using h0_idx
          have htail : (fun r : Fin M ↦ c r.succ) = 0 := by
            refine hind' _ ?_
            ext i
            have hi := congrFun hc i.succ
            rw [Fin.sum_univ_succ] at hi
            simpa [m, hc0, Finset.sum_apply] using hi
          ext idx
          refine Fin.cases hc0 (fun r ↦ congrFun htail r) idx
        · have hm0_not : m 0 ∉ V := fun hm0 ↦ one_ne_zero (hall0 (m 0) hm0)
          have hmr_iff : ∀ r : Fin M, m r.succ ∈ V ↔ m' r ∈ V' := fun _ ↦ Iff.rfl
          constructor
          · intro hu r
            refine Fin.cases ?_ (fun s ↦ ?_) r
            · exact Or.inl (hall0 u hu)
            · have hu_cons : Fin.cons 0 (fun i : Fin M ↦ u i.succ) = u := by
                ext idx; refine Fin.cases (hall0 u hu).symm (fun _ ↦ rfl) idx
              have hu_tail : (fun i : Fin M ↦ u i.succ) ∈ V' := by
                change Fin.cons 0 _ ∈ V; rwa [hu_cons]
              rcases (hmem' _).mp hu_tail s with hcs | hms
              · exact Or.inl hcs
              · exact Or.inr ((hmr_iff s).mpr hms)
          · intro hall
            have hu0 : u 0 = 0 := (hall 0).resolve_right hm0_not
            have hu_tail : (fun i : Fin M ↦ u i.succ) ∈ V' :=
              (hmem' _).mpr fun s ↦ (hall s.succ).imp id (hmr_iff s).mp
            have hu_cons : Fin.cons 0 (fun i : Fin M ↦ u i.succ) = u := by
              ext idx; refine Fin.cases hu0.symm (fun _ ↦ rfl) idx
            rw [← hu_cons]
            exact hu_tail
      · push Not at hall0
        obtain ⟨v₀, hv₀V, hv₀0⟩ := hall0
        let e₀ : Fin (M + 1) → F := (v₀ 0)⁻¹ • v₀
        have he₀V : e₀ ∈ V := hsmul (v₀ 0)⁻¹ hv₀V
        have he₀0 : e₀ 0 = 1 := by dsimp [e₀]; exact inv_mul_cancel₀ hv₀0
        let m : Fin (M + 1) → Fin (M + 1) → F :=
          Fin.cons e₀ (fun r ↦ Fin.cons 0 (m' r))
        let projTail (u : Fin (M + 1) → F) : Fin M → F :=
          fun i ↦ u i.succ - u 0 * e₀ i.succ
        let coord : Fin (M + 1) → (Fin (M + 1) → F) →+ F :=
          Fin.cons
            (AddMonoidHom.mk' (fun u ↦ u 0) (fun _ _ ↦ rfl))
            (fun r ↦ AddMonoidHom.mk' (fun u ↦ coord' r (projTail u))
              (fun u₁ u₂ ↦ by
                have hpt : projTail (u₁ + u₂) = projTail u₁ + projTail u₂ := by
                  ext i; dsimp [projTail]; ring
                rw [hpt, map_add]))
        refine ⟨m, coord, fun u ↦ ?_, fun c hc ↦ ?_, fun u ↦ ?_⟩
        · ext idx
          rw [Fin.sum_univ_succ]
          refine Fin.cases ?_ (fun i ↦ ?_) idx
          · simp [m, coord, he₀0, Finset.sum_apply]
          · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, m, coord,
              Fin.cons_zero, Fin.cons_succ, AddMonoidHom.mk'_apply, smul_eq_mul]
            have hexp_i := congrFun (hexp' (projTail u)) i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projTail] at hexp_i
            linear_combination hexp_i
        · have hc0 : c 0 = 0 := by
            have h0_idx := congrFun hc 0
            rw [Fin.sum_univ_succ] at h0_idx
            simpa [m, he₀0, Finset.sum_apply] using h0_idx
          have htail : (fun r : Fin M ↦ c r.succ) = 0 := by
            refine hind' _ ?_
            ext i
            have hi := congrFun hc i.succ
            rw [Fin.sum_univ_succ] at hi
            simpa [m, hc0, Finset.sum_apply] using hi
          ext idx
          refine Fin.cases hc0 (fun r ↦ congrFun htail r) idx
        · have hu_decomp : u = u 0 • e₀ + Fin.cons 0 (projTail u) := by
            ext idx
            refine Fin.cases (by simp [he₀0]) (fun i ↦ by dsimp [projTail]; simp) idx
          constructor
          · intro hu r
            refine Fin.cases (Or.inr he₀V) (fun s ↦ ?_) r
            have hcons_V : Fin.cons 0 (projTail u) ∈ V := by
              have hsub : Fin.cons 0 (projTail u) = u + (-u 0) • e₀ := by
                ext idx
                refine Fin.cases (by simp [he₀0]) (fun i ↦ by dsimp [projTail]; simp; ring) idx
              rw [hsub]
              exact hadd _ hu _ (hsmul (-u 0) he₀V)
            exact ((hmem' (projTail u)).mp hcons_V s).imp id id
          · intro hall
            have htail_V : projTail u ∈ V' :=
              (hmem' (projTail u)).mpr fun s ↦ hall s.succ
            rw [hu_decomp]
            exact hadd _ (hsmul (u 0) he₀V) _ htail_V

/-- **Lemma 4.2 (`lem:basis`, Degree-adapted basis on `T → F`, Section 4.1 L983–1001)**:
for any finite subset `T : Finset (ι → F)` (`[Field F]`) and `d : ℕ`, there exist a basis
`m : Fin T.card → ((T : Set (ι → F)) → F)` and additive coordinate maps
`coord : Fin T.card → (((T : Set (ι → F)) → F) →+ F)` such that every `f` expands uniquely as
`∑ r, coord r f • m r`, with
`IsPolyDegreeLEOn T d f ↔ ∀ r, coord r f = 0 ∨ IsPolyDegreeLEOn T d (m r)`.
-/
theorem lemma_4_2_degree_adapted_basis {ι F : Type*} [Field F]
    (T : Finset (ι → F)) (d : ℕ) :
    let T_set : Set (ι → F) := (T : Set (ι → F))
    ∃ (m : Fin T.card → (T_set → F)) (coord : Fin T.card → ((T_set → F) →+ F)),
      (∀ f : T_set → F, f = ∑ r : Fin T.card, coord r f • m r) ∧
      (∀ c : Fin T.card → F, ∑ r : Fin T.card, c r • m r = 0 → c = 0) ∧
      (∀ f : T_set → F,
        IsPolyDegreeLEOn T_set d f ↔
          ∀ r : Fin T.card, coord r f = 0 ∨ IsPolyDegreeLEOn T_set d (m r)) := by
  classical
  dsimp only
  let T_set : Set (ι → F) := (T : Set (ι → F))
  let eT : Fin T.card ≃ T_set := Fintype.equivOfCardEq (by simp [T_set])
  let V : Set (Fin T.card → F) := {u | IsPolyDegreeLEOn T_set d (u ∘ eT.symm)}
  have h0 : (0 : Fin T.card → F) ∈ V := ⟨0, by simp, fun _ ↦ by simp⟩
  have hadd : ∀ u₁ ∈ V, ∀ u₂ ∈ V, u₁ + u₂ ∈ V := by
    rintro u₁ ⟨P₁, hP₁, he₁⟩ u₂ ⟨P₂, hP₂, he₂⟩
    refine ⟨P₁ + P₂, (MvPolynomial.totalDegree_add P₁ P₂).trans (max_le hP₁ hP₂), fun x ↦ ?_⟩
    simp [he₁ x, he₂ x]
  have hsmul : ∀ (c : F) {u}, u ∈ V → c • u ∈ V := by
    rintro c u ⟨P, hP, he⟩
    refine ⟨MvPolynomial.C c * P, ?_, fun x ↦ by simp [he x]⟩
    calc (MvPolynomial.C c * P).totalDegree
      _ ≤ (MvPolynomial.C c).totalDegree + P.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + d := Nat.add_le_add (by simp) hP
      _ = d := Nat.zero_add d
  obtain ⟨m₀, coord₀, hexp₀, hind₀, hmem₀⟩ :=
    exists_subspace_adapted_basis_fin T.card V h0 hadd hsmul
  refine ⟨fun r x ↦ m₀ r (eT.symm x),
    fun r ↦ AddMonoidHom.mk' (fun f ↦ coord₀ r (f ∘ eT)) (fun f₁ f₂ ↦ by
      have : (f₁ + f₂) ∘ eT = (f₁ ∘ eT) + (f₂ ∘ eT) := rfl
      rw [this, map_add]),
    fun f ↦ ?_, fun c hc ↦ ?_, fun f ↦ ?_⟩
  · ext x
    have hx := congrFun (hexp₀ (f ∘ eT)) (eT.symm x)
    simpa [Finset.sum_apply] using hx
  · refine hind₀ c ?_
    ext i
    have hx := congrFun hc (eT i)
    simpa [Finset.sum_apply] using hx
  · have hf_comp : ((f ∘ eT) ∘ eT.symm) = f := by ext x; simp
    have h1 := hmem₀ (f ∘ eT)
    simp only [V, Set.mem_ofPred_eq, hf_comp] at h1
    exact h1

/-! ### 2. Claim 4.5 (`clm:goodmufinal`): Exact Degree on `balancedSet S (s^3)` -/

/-- Auxiliary elementary exponential dominance `(t + 1) ^ s * (s - 1) ^ t < s ^ t` at `t = s ^ 3`
for all `s ≥ 3`. -/
private lemma balanced_multinomial_ineq {s : ℕ} (hs : 3 ≤ s) :
    (s ^ 3 + 1) ^ s * (s - 1) ^ (s ^ 3) < s ^ (s ^ 3) := by
  by_cases hs9 : s < 9
  · interval_cases s
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have h7 : 344 * 6 ^ 49 < 7 ^ 49 := by norm_num
      have he1 : 7 ^ 3 = 49 * 7 := by norm_num
      have he2 : 7 ^ 3 + 1 = 344 := by norm_num
      have he3 : 7 - 1 = 6 := rfl
      rw [he2, he3, he1, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_lt_pow_left h7 (by omega)
    · have h8 : 513 * 7 ^ 64 < 8 ^ 64 := by norm_num
      have he1 : 8 ^ 3 = 64 * 8 := by norm_num
      have he2 : 8 ^ 3 + 1 = 513 := by norm_num
      have he3 : 8 - 1 = 7 := rfl
      rw [he2, he3, he1, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_lt_pow_left h8 (by omega)
  · push Not at hs9
    have h2pow_gt : ∀ m : ℕ, 9 ≤ m → m ^ 3 + 1 < 2 ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
          have hm2 : 3 * m + 3 ≤ m * m := by nlinarith
          have hm3 : m * (3 * m + 3) ≤ m * (m * m) := Nat.mul_le_mul_left m hm2
          have hpoly : (m + 1) ^ 3 + 1 ≤ 2 * (m ^ 3 + 1) := by
            linarith [hm3,
              show m * (3 * m + 3) = 3 * m ^ 2 + 3 * m by ring,
              show m * (m * m) = m ^ 3 by ring,
              show (m + 1) ^ 3 + 1 = m ^ 3 + 3 * m ^ 2 + 3 * m + 2 by ring]
          calc (m + 1) ^ 3 + 1 ≤ 2 * (m ^ 3 + 1) := hpoly
            _ < 2 * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left ih (by omega)
            _ = 2 ^ (m + 2) := by ring
    have hbase_ge2 : (2 : ℝ) ≤ ((s : ℝ) / ((s - 1 : ℕ) : ℝ)) ^ (s - 1) := by
      have hsm1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
      have hrw : (s : ℝ) / ((s - 1 : ℕ) : ℝ) = 1 + 1 / ((s - 1 : ℕ) : ℝ) := by
        have : (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm
        rw [this]; field_simp
      rw [hrw]
      have hbern := one_add_mul_le_pow (a := 1 / ((s - 1 : ℕ) : ℝ))
        (by linarith [show (0 : ℝ) ≤ 1 / ((s - 1 : ℕ) : ℝ) by positivity]) (s - 1)
      rw [mul_one_div_cancel hsm1_pos.ne'] at hbern
      linarith
    have hexp_le : (s - 1) * (s * (s + 1)) ≤ s ^ 3 := by
      have h1 : (s - 1) * (s * (s + 1)) + s = s ^ 3 := by
        zify [show 1 ≤ s by omega]; ring
      omega
    have hpow_ge : ((2 : ℝ) ^ (s + 1)) ^ s ≤
        (((s : ℝ) / ((s - 1 : ℕ) : ℝ)) ^ (s ^ 3)) := by
      calc ((2 : ℝ) ^ (s + 1)) ^ s
        _ = (2 : ℝ) ^ (s * (s + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ (((s : ℝ) / ((s - 1 : ℕ) : ℝ)) ^ (s - 1)) ^ (s * (s + 1)) :=
            pow_le_pow_left₀ (by norm_num) hbase_ge2 _
        _ = ((s : ℝ) / ((s - 1 : ℕ) : ℝ)) ^ ((s - 1) * (s * (s + 1))) := (pow_mul _ _ _).symm
        _ ≤ ((s : ℝ) / ((s - 1 : ℕ) : ℝ)) ^ (s ^ 3) := by
            refine pow_le_pow_right₀ ?_ hexp_le
            rw [one_le_div (by exact_mod_cast (by omega : 0 < s - 1))]
            exact_mod_cast (by omega : s - 1 ≤ s)
    have hlt_2pow : (((s ^ 3 + 1 : ℕ) : ℝ)) ^ s < ((2 : ℝ) ^ (s + 1)) ^ s := by
      have h1 : ((s ^ 3 + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (s + 1) := by
        exact_mod_cast h2pow_gt s hs9
      exact pow_lt_pow_left₀ h1 (by positivity) (by omega)
    have hlt_div : (((s ^ 3 + 1 : ℕ) : ℝ)) ^ s <
        ((s : ℝ) ^ (s ^ 3)) / (((s - 1 : ℕ) : ℝ) ^ (s ^ 3)) := by
      rw [← div_pow]
      exact hlt_2pow.trans_le hpow_ge
    have hsm_pow_pos : (0 : ℝ) < (((s - 1 : ℕ) : ℝ) ^ (s ^ 3)) := by
      have : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
      positivity
    have hreal := (lt_div_iff₀ hsm_pow_pos).mp hlt_div
    exact_mod_cast hreal

/-- `(s - 1) ^ (s ^ 3) < (balancedSet S (s ^ 3)).card` for every `S : Finset F` of cardinality
`s ≥ 2`. -/
theorem card_balancedSet_cube_gt {F : Type*} [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) :
    (S.card - 1) ^ (S.card ^ 3) < (balancedSet S (S.card ^ 3)).card := by
  classical
  let s := S.card
  let t := s ^ 3
  have hdiv : s ∣ t := ⟨s ^ 2, by dsimp [t]; ring⟩
  rcases eq_or_lt_of_le hs with hs2 | hs3
  · have hs_eq2 : s = 2 := hs2.symm
    have hlhs : (s - 1) ^ t = 1 := by dsimp [t]; rw [hs_eq2]; norm_num
    rw [hlhs]
    have hev : (Fintype.card S) = 2 := by rw [Fintype.card_coe]; exact hs_eq2
    let eS : Fin 2 ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hev])
    let a₀ : S := eS 0
    let a₁ : S := eS 1
    have ha_ne : a₀ ≠ a₁ := fun h ↦ Fin.zero_ne_one (eS.injective h)
    have hS_univ : (Finset.univ : Finset S) = {a₀, a₁} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx_eq : eS (eS.symm x) = x := eS.apply_symm_apply x
      rcases Fin.eq_zero_or_eq_succ (eS.symm x) with h0 | ⟨j, hj⟩
      · left; rw [← hx_eq, h0]
      · have hj0 : j = 0 := Subsingleton.elim j 0
        right; rw [← hx_eq, hj, hj0]; rfl
    let z₁ : Fin t → S := fun i ↦ if i.1 < 4 then a₀ else a₁
    let z₂ : Fin t → S := fun i ↦ if i.1 < 4 then a₁ else a₀
    have ht8 : t = 8 := by dsimp [t]; rw [hs_eq2]; norm_num
    have hz_ne : z₁ ≠ z₂ := by
      intro h
      have h0 := congrFun h ⟨0, by omega⟩
      exact ha_ne (by simpa [z₁, z₂] using h0)
    have hz₁_mem : z₁ ∈ balancedSet S t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv, fun a ↦ ?_⟩
      have ha_cases : a = a₀ ∨ a = a₁ := by
        have : a ∈ ({a₀, a₁} : Finset S) := hS_univ ▸ Finset.mem_univ a
        simpa using this
      have hts : t / s = 4 := by rw [ht8, hs_eq2]
      rw [hts]
      rcases ha_cases with rfl | rfl
      · have heq : (Finset.univ.filter fun i : Fin t ↦ z₁ i = a₀) =
            Finset.image (Fin.castLE (by omega : 4 ≤ t)) Finset.univ := by
          ext i; simp only [z₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; by_cases hlt : i.1 < 4
            · exact ⟨⟨i.1, hlt⟩, by ext; rfl⟩
            · simp [hlt, ha_ne.symm] at h
          · rintro ⟨j, rfl⟩; simp [j.2]
        rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
      · have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
          (p := fun i : Fin t ↦ i.1 < 4)
        have hf1 : (Finset.univ.filter fun i : Fin t ↦ z₁ i = a₁) =
            Finset.univ.filter (fun i : Fin t ↦ ¬ i.1 < 4) := by
          ext i; simp only [z₁, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlt : i.1 < 4 <;> simp [hlt, ha_ne]
        have hf2 : (Finset.univ.filter fun i : Fin t ↦ i.1 < 4).card = 4 := by
          have heq : (Finset.univ.filter fun i : Fin t ↦ i.1 < 4) =
              Finset.image (Fin.castLE (by omega : 4 ≤ t)) Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h ↦ ⟨⟨i.1, h⟩, by ext; rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
          rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
        rw [hf1]; rw [hf2, Finset.card_univ, Fintype.card_fin] at hc; omega
    have hz₂_mem : z₂ ∈ balancedSet S t := by
      let perm_rev : Fin t ≃ Fin t :=
        { toFun := fun i ↦ ⟨t - 1 - i.1, by omega⟩
          invFun := fun i ↦ ⟨t - 1 - i.1, by omega⟩
          left_inv := fun i ↦ by ext; dsimp; omega
          right_inv := fun i ↦ by ext; dsimp; omega }
      have hz₂_eq : z₂ = z₁ ∘ perm_rev := by
        ext i; dsimp [z₁, z₂, perm_rev]
        by_cases hlt : i.1 < 4
        · have hge : ¬ t - 1 - i.1 < 4 := by omega
          simp only [hlt, hge, ↓reduceIte]
        · have hlt2 : t - 1 - i.1 < 4 := by omega
          simp only [hlt, hlt2, ↓reduceIte]
      rw [hz₂_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv, fun a ↦ ?_⟩
      have h1 := (Finset.mem_filter.mp hz₁_mem).2.2 a
      rw [← h1]
      exact Finset.card_bij (fun i _ ↦ perm_rev i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ perm_rev.injective h)
        (fun j hj ↦ ⟨perm_rev.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, perm_rev.apply_symm_apply j⟩)
    exact Finset.one_lt_card.mpr ⟨z₁, hz₁_mem, z₂, hz₂_mem, hz_ne⟩
  · let m_target := s ^ 2
    have htm : t = s * m_target := by dsimp [t, m_target]; ring
    have hts_div : t / s = m_target := by rw [htm, Nat.mul_div_cancel_left _ (by omega)]
    let cntOf (z : Fin t → S) (a : S) : ℕ := (Finset.univ.filter fun i : Fin t ↦ z i = a).card
    have hsum_cnt : ∀ z : Fin t → S, ∑ a : S, cntOf z a = t := by
      intro z
      dsimp [cntOf]
      have hpart : (Finset.univ : Finset (Fin t)) =
          (Finset.univ : Finset S).biUnion (fun a ↦ Finset.univ.filter fun i : Fin t ↦ z i =
            a) := by
        ext i; simp
      have hc := congrArg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hc
      · exact hc.symm
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    let imbal (c : S → ℕ) : ℕ := ∑ a : S, (max (c a) m_target - min (c a) m_target)
    have hmax_fiber : ∀ (B_imb : ℕ) (c : S → ℕ),
        imbal c = B_imb → ∑ a : S, c a = t →
        (Finset.univ.filter fun z : Fin t → S ↦ cntOf z = c).card ≤ (balancedSet S t).card := by
      intro B_imb
      induction B_imb using Nat.strong_induction_on with
      | ind B_imb ih =>
          intro c hB hsum_c
          by_cases hall_eq : ∀ a : S, c a = m_target
          · have hsub : (Finset.univ.filter fun z : Fin t → S ↦ cntOf z = c) ⊆
                balancedSet S t := by
              intro z hz
              have hcz := (Finset.mem_filter.mp hz).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdiv, fun a ↦ ?_⟩
              rw [hts_div, ← hall_eq a, ← hcz]
            exact Finset.card_le_card hsub
          · push Not at hall_eq
            obtain ⟨a₀, ha₀_ne⟩ := hall_eq
            have hex_hi : ∃ a_hi : S, m_target < c a_hi := by
              by_contra hle_all
              push Not at hle_all
              have hlt : c a₀ < m_target := lt_of_le_of_ne (hle_all a₀) ha₀_ne
              have hsum_lt : ∑ a : S, c a < ∑ _a : S, m_target :=
                Finset.sum_lt_sum (fun a _ ↦ hle_all a) ⟨a₀, Finset.mem_univ a₀, hlt⟩
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
                at hsum_lt
              change _ < s * m_target at hsum_lt
              omega
            have hex_lo : ∃ a_lo : S, c a_lo < m_target := by
              by_contra hge_all
              push Not at hge_all
              obtain ⟨a_hi, hgt⟩ := hex_hi
              have hsum_gt : ∑ _a : S, m_target < ∑ a : S, c a :=
                Finset.sum_lt_sum (fun a _ ↦ hge_all a) ⟨a_hi, Finset.mem_univ a_hi, hgt⟩
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
                at hsum_gt
              change s * m_target < _ at hsum_gt
              omega
            obtain ⟨a_hi, ha_hi⟩ := hex_hi
            obtain ⟨a_lo, ha_lo⟩ := hex_lo
            have hne_hl : a_hi ≠ a_lo := fun h ↦ by subst h; omega
            let c' : S → ℕ := fun a ↦
              if a = a_hi then c a_hi - 1 else if a = a_lo then c a_lo + 1 else c a
            have hsum_c' : ∑ a : S, c' a = t := by
              rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ a_hi),
                ← Finset.add_sum_erase (Finset.univ.erase a_hi) c'
                  (Finset.mem_erase.mpr ⟨hne_hl.symm, Finset.mem_univ a_lo⟩)]
              rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ a_hi),
                ← Finset.add_sum_erase (Finset.univ.erase a_hi) c
                  (Finset.mem_erase.mpr ⟨hne_hl.symm, Finset.mem_univ a_lo⟩)] at hsum_c
              have her : ∑ a ∈ (Finset.univ.erase a_hi).erase a_lo, c' a =
                  ∑ a ∈ (Finset.univ.erase a_hi).erase a_lo, c a :=
                Finset.sum_congr rfl fun a ha ↦ by
                  have h1 := (Finset.mem_erase.mp ha).1
                  have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                  simp [c', h1, h2]
              rw [her]
              simp only [c', ↓reduceIte, hne_hl.symm]
              omega
            have himb_lt : imbal c' < B_imb := by
              rw [← hB]
              dsimp only [imbal]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a_hi),
                ← Finset.add_sum_erase (Finset.univ.erase a_hi) _
                  (Finset.mem_erase.mpr ⟨hne_hl.symm, Finset.mem_univ a_lo⟩)]
              conv_rhs =>
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a_hi),
                  ← Finset.add_sum_erase (Finset.univ.erase a_hi) _
                    (Finset.mem_erase.mpr ⟨hne_hl.symm, Finset.mem_univ a_lo⟩)]
              have her : ∑ a ∈ (Finset.univ.erase a_hi).erase a_lo,
                  (max (c' a) m_target - min (c' a) m_target) =
                  ∑ a ∈ (Finset.univ.erase a_hi).erase a_lo,
                    (max (c a) m_target - min (c a) m_target) :=
                Finset.sum_congr rfl fun a ha ↦ by
                  have h1 := (Finset.mem_erase.mp ha).1
                  have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                  simp [c', h1, h2]
              rw [her]
              simp only [c', ↓reduceIte, hne_hl.symm]
              have h1 : max (c a_hi - 1) m_target = c a_hi - 1 := Nat.max_eq_left (by omega)
              have h2 : min (c a_hi - 1) m_target = m_target := Nat.min_eq_right (by omega)
              have h3 : max (c a_hi) m_target = c a_hi := Nat.max_eq_left (by omega)
              have h4 : min (c a_hi) m_target = m_target := Nat.min_eq_right (by omega)
              have h5 : max (c a_lo + 1) m_target = m_target := Nat.max_eq_right (by omega)
              have h6 : min (c a_lo + 1) m_target = c a_lo + 1 := Nat.min_eq_left (by omega)
              have h7 : max (c a_lo) m_target = m_target := Nat.max_eq_right (by omega)
              have h8 : min (c a_lo) m_target = c a_lo := Nat.min_eq_left (by omega)
              rw [h1, h2, h3, h4, h5, h6, h7, h8]
              omega
            let Fc := Finset.univ.filter fun z : Fin t → S ↦ cntOf z = c
            let Fc' := Finset.univ.filter fun z' : Fin t → S ↦ cntOf z' = c'
            let Pairs_c := Fc.biUnion (fun z ↦
              (Finset.univ.filter fun i : Fin t ↦ z i = a_hi).image (fun i ↦ (z, i)))
            let Pairs_c' := Fc'.biUnion (fun z' ↦
              (Finset.univ.filter fun i : Fin t ↦ z' i = a_lo).image (fun i ↦ (z', i)))
            have hcnt_upd : ∀ (z : Fin t → S) (i : Fin t) (u v : S),
                u ≠ v → z i = u →
                cntOf (Function.update z i v) =
                  fun a ↦ if a = u then cntOf z u - 1
                    else if a = v then cntOf z v + 1 else cntOf z a := by
              intro z i u v huv hzi
              ext a
              dsimp [cntOf]
              by_cases hau : a = u
              · subst hau
                simp only [↓reduceIte]
                have hi_mem : i ∈ Finset.univ.filter (fun j : Fin t ↦ z j = a) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
                have her : (Finset.univ.filter fun j : Fin t ↦ Function.update z i v j = a) =
                    (Finset.univ.filter fun j : Fin t ↦ z j = a).erase i := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  by_cases hji : j = i
                  · subst hji; simp [huv.symm]
                  · simp [hji]
                rw [her, Finset.card_erase_of_mem hi_mem]
              · simp only [hau, ↓reduceIte]
                by_cases hav : a = v
                · subst hav
                  simp only [↓reduceIte]
                  have hi_not : i ∉ Finset.univ.filter (fun j : Fin t ↦ z j = a) := by
                    simp [hzi, huv]
                  have hins : (Finset.univ.filter fun j : Fin t ↦ Function.update z i a j = a) =
                      insert i (Finset.univ.filter fun j : Fin t ↦ z j = a) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                    by_cases hji : j = i
                    · subst hji; simp
                    · simp [hji]
                  rw [hins, Finset.card_insert_of_notMem hi_not]
                · simp only [hav, ↓reduceIte]
                  congr 1; ext j
                  by_cases hji : j = i
                  · subst hji; simp [hzi, Ne.symm hav, Ne.symm hau]
                  · simp [Function.update_of_ne hji]
            have hbij_pairs : Pairs_c.card = Pairs_c'.card := by
              refine Finset.card_bij
                (fun p _ ↦ (Function.update p.1 p.2 a_lo, p.2))
                (fun ⟨z, i⟩ hp ↦ ?_)
                (fun ⟨z₁, i₁⟩ hp₁ ⟨z₂, i₂⟩ hp₂ hEq ↦ ?_)
                (fun ⟨z', i⟩ hp' ↦ ?_)
              · rcases Finset.mem_biUnion.mp hp with ⟨z₀, hz₀, himg⟩
                rcases Finset.mem_image.mp himg with ⟨i₀, hi₀, hpair⟩
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                have hcz := (Finset.mem_filter.mp hz₀).2
                have hzi := (Finset.mem_filter.mp hi₀).2
                refine Finset.mem_biUnion.mpr ⟨Function.update z₀ i₀ a_lo,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp⟩,
                    rfl⟩⟩
                rw [hcnt_upd z₀ i₀ a_hi a_lo hne_hl hzi, hcz]
              · rcases Prod.mk.inj hEq with ⟨hupd, hi_eq⟩
                subst hi_eq
                rcases Finset.mem_biUnion.mp hp₁ with ⟨_, _, himg₁⟩
                rcases Finset.mem_image.mp himg₁ with ⟨_, hi₁, hp1⟩
                rcases Finset.mem_biUnion.mp hp₂ with ⟨_, _, himg₂⟩
                rcases Finset.mem_image.mp himg₂ with ⟨_, hi₂, hp2⟩
                have hz1i : z₁ i₁ = a_hi := by
                  rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
                  exact (Finset.mem_filter.mp hi₁).2
                have hz2i : z₂ i₁ = a_hi := by
                  rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                  exact (Finset.mem_filter.mp hi₂).2
                refine Prod.ext (funext fun j ↦ ?_) rfl
                by_cases hj : j = i₁
                · subst hj; exact hz1i.trans hz2i.symm
                · have := congrFun hupd j
                  simpa [Function.update_of_ne hj] using this
              · rcases Finset.mem_biUnion.mp hp' with ⟨z₀', hz₀', himg⟩
                rcases Finset.mem_image.mp himg with ⟨i₀, hi₀, hpair⟩
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                have hcz' := (Finset.mem_filter.mp hz₀').2
                have hzi' := (Finset.mem_filter.mp hi₀).2
                let z₀ := Function.update z₀' i₀ a_hi
                have hupd_back : Function.update z₀ i₀ a_lo = z₀' := by
                  ext j; by_cases hj : j = i₀
                  · subst hj; simp [z₀, hzi']
                  · simp [z₀, Function.update_of_ne hj]
                refine ⟨(z₀, i₀), Finset.mem_biUnion.mpr ⟨z₀,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                  Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
                    by simp [z₀]⟩,
                    rfl⟩⟩, Prod.ext hupd_back rfl⟩
                rw [hcnt_upd z₀' i₀ a_lo a_hi hne_hl.symm hzi', hcz']
                ext a
                by_cases h1 : a = a_lo
                · subst h1; simp [c', hne_hl.symm]
                · by_cases h2 : a = a_hi
                  · subst h2; simp [c', h1]; omega
                  · simp [c', h1, h2]
            have hcard_Pc : Pairs_c.card = Fc.card * c a_hi := by
              dsimp [Pairs_c]
              rw [Finset.card_biUnion]
              · trans (∑ _z ∈ Fc, c a_hi)
                · refine Finset.sum_congr rfl fun z hz ↦ ?_
                  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
                  change cntOf z a_hi = c a_hi
                  rw [(Finset.mem_filter.mp hz).2]
                · rw [Finset.sum_const, smul_eq_mul]
              · intro z₁ _ z₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro p hp₁ hp₂
                rcases Finset.mem_image.mp hp₁ with ⟨_, _, h1⟩
                rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
                exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
            have hcard_Pc' : Pairs_c'.card = Fc'.card * (c a_lo + 1) := by
              dsimp [Pairs_c']
              rw [Finset.card_biUnion]
              · trans (∑ _z' ∈ Fc', (c a_lo + 1))
                · refine Finset.sum_congr rfl fun z' hz' ↦ ?_
                  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
                  change cntOf z' a_lo = c a_lo + 1
                  rw [(Finset.mem_filter.mp hz').2]
                  simp [c', hne_hl.symm]
                · rw [Finset.sum_const, smul_eq_mul]
              · intro z₁ _ z₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro p hp₁ hp₂
                rcases Finset.mem_image.mp hp₁ with ⟨_, _, h1⟩
                rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
                exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
            rw [hcard_Pc, hcard_Pc'] at hbij_pairs
            have hFc_le_Fc' : Fc.card ≤ Fc'.card := by
              have hle_mul : Fc.card * c a_hi ≤ Fc'.card * c a_hi := by
                rw [hbij_pairs]
                exact Nat.mul_le_mul_left _ (by omega)
              exact Nat.le_of_mul_le_mul_right hle_mul (by omega)
            exact hFc_le_Fc'.trans (ih (imbal c') himb_lt c' rfl hsum_c')
    let AllCounts := (Finset.univ : Finset (S → Fin (t + 1))).filter
      (fun c ↦ ∑ a : S, (c a).1 = t)
    have hpart_all : (Finset.univ : Finset (Fin t → S)) =
        AllCounts.biUnion (fun c ↦
          Finset.univ.filter fun z : Fin t → S ↦ cntOf z = fun a ↦ (c a).1) := by
      ext z
      simp only [AllCounts, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter,
        true_and, true_iff]
      refine ⟨fun a ↦ ⟨cntOf z a, Nat.lt_succ_of_le ?_⟩, hsum_cnt z, rfl⟩
      rw [← hsum_cnt z]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    have hst_le : s ^ t ≤ (t + 1) ^ s * (balancedSet S t).card := by
      have h1 : Fintype.card (Fin t → S) = s ^ t := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← h1, ← Finset.card_univ, hpart_all]
      calc (AllCounts.biUnion (fun c ↦
            Finset.univ.filter fun z : Fin t → S ↦ cntOf z = fun a ↦ (c a).1)).card
        _ ≤ ∑ c ∈ AllCounts,
              (Finset.univ.filter fun z : Fin t → S ↦ cntOf z = fun a ↦ (c a).1).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ AllCounts, (balancedSet S t).card :=
            Finset.sum_le_sum fun c hc ↦
              hmax_fiber _ _ rfl (Finset.mem_filter.mp hc).2
        _ = AllCounts.card * (balancedSet S t).card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (t + 1) ^ s * (balancedSet S t).card := by
            refine Nat.mul_le_mul_right _ ?_
            calc AllCounts.card ≤ Fintype.card (S → Fin (t + 1)) := Finset.card_le_univ AllCounts
              _ = (t + 1) ^ s := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hineq := balanced_multinomial_ineq hs3
    change (t + 1) ^ s * (s - 1) ^ t < s ^ t at hineq
    have hmul_lt := hineq.trans_le hst_le
    exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)

/-- Embed `balancedSet S m` into `(Fin m → F)`. -/
def balancedToSet {F : Type*} [DecidableEq F] (S : Finset F) (m : ℕ) : Set (Fin m → F) :=
  (fun z : Fin m → S ↦ fun i ↦ (z i).1) '' (balancedSet S m : Set (Fin m → S))

/-- Coercing the image of `balancedSet S m` under subtype projection equals `balancedToSet S m`. -/
theorem coe_image_balancedSet {F : Type*} [DecidableEq F] (S : Finset F) (m : ℕ) :
    (((balancedSet S m).image (fun z i ↦ (z i).1) : Finset (Fin m → F)) : Set (Fin m → F)) =
      balancedToSet S m := by
  ext x; simp [balancedToSet]

/-- Equivalence between `(balancedSet S m : Type*)` and `balancedToSet S m`. -/
def balancedEquivSet {F : Type*} [DecidableEq F] (S : Finset F) (m : ℕ) :
    (balancedSet S m : Set (Fin m → S)) ≃ balancedToSet S m where
  toFun := fun z ↦ ⟨fun i ↦ (z.1 i).1, ⟨z.1, z.2, rfl⟩⟩
  invFun := fun x ↦
    let hmem_i : ∀ i : Fin m, x.1 i ∈ S := fun i ↦ by
      obtain ⟨z, _, hz⟩ := x.2
      rw [← hz]; exact (z i).2
    ⟨fun i ↦ ⟨x.1 i, hmem_i i⟩,
    by
      obtain ⟨z, hzB, hz⟩ := x.2
      have heq : (fun i : Fin m ↦ (⟨x.1 i, hmem_i i⟩ : S)) = z := by
        ext i; exact (congrFun hz i).symm
      rwa [heq]⟩
  left_inv := fun z ↦ by ext i; rfl
  right_inv := fun x ↦ by ext i; rfl

/-- Finite-type instance on `balancedToSet S m` via `balancedEquivSet S m`. -/
instance instFintypeBalancedToSet {F : Type*} [DecidableEq F] (S : Finset F) (m : ℕ) :
    Fintype (balancedToSet S m) :=
  Fintype.ofEquiv (balancedSet S m : Set (Fin m → S)) (balancedEquivSet S m)

/-- **Claim 4.5 (`clm:goodmufinal`, Exact degree of `z_1^{d'}` on `balancedSet S (s^3)`, Section 4.2
L1071 & L1110–1114)**: for any field `F`, `S : Finset F` of cardinality `s ≥ 2`, `t = s ^ 3`
(`t ≥ 1`), and `0 ≤ d' ≤ s - 1`, the function `z ↦ z_0 ^ d'` on `balancedToSet S t` has algebraic
degree `≤ d'` and (when `1 ≤ d'`) does NOT have algebraic degree `≤ d' - 1`. -/
theorem claim_4_5_goodmufinal {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) {d' : ℕ} (hd' : d' ≤ S.card - 1) :
    let t := S.card ^ 3
    have ht_pos : 0 < t := Nat.pow_pos (by omega)
    let f_pow : balancedToSet S t → F := fun x ↦ (x.1 ⟨0, ht_pos⟩) ^ d'
    IsPolyDegreeLEOn (balancedToSet S t) d' f_pow ∧
    (1 ≤ d' → ¬ IsPolyDegreeLEOn (balancedToSet S t) (d' - 1) f_pow) := by
  classical
  dsimp only
  let s := S.card
  let t := s ^ 3
  have ht_pos : 0 < t := Nat.pow_pos (by omega)
  let idx0 : Fin t := ⟨0, ht_pos⟩
  let B_set := balancedToSet S t
  refine ⟨⟨MvPolynomial.X idx0 ^ d', ?_, fun x ↦ by simp; rfl⟩, fun hd'1 hlow ↦ ?_⟩
  · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_single_index rfl]
  · rcases hlow with ⟨P₀, hP₀_deg, hP₀_eval⟩
    let Q₀ : MvPolynomial (Fin t) F := P₀ * MvPolynomial.X idx0 ^ (s - 1 - d')
    have hQ₀_deg : Q₀.totalDegree ≤ s - 2 := by
      calc Q₀.totalDegree
        _ ≤ P₀.totalDegree + (MvPolynomial.X (R := F) idx0 ^ (s - 1 - d')).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ (d' - 1) + (s - 1 - d') := by
            refine Nat.add_le_add hP₀_deg ?_
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
              Finsupp.sum_single_index rfl]
        _ = s - 2 := by omega
    have hQ₀_eval : ∀ x : B_set, MvPolynomial.eval x.1 Q₀ = (x.1 idx0) ^ (s - 1) := by
      intro x
      dsimp [Q₀]
      rw [map_mul, map_pow, MvPolynomial.eval_X, hP₀_eval x]
      change (x.1 idx0) ^ d' * (x.1 idx0) ^ (s - 1 - d') = _
      rw [← pow_add, show d' + (s - 1 - d') = s - 1 by omega]
    have hex_Ri : ∀ i : Fin t, ∃ R_i : MvPolynomial (Fin t) F,
        R_i.totalDegree ≤ s - 2 ∧ ∀ x : B_set, MvPolynomial.eval x.1 R_i = (x.1 i) ^ (s - 1) := by
      intro i
      let σ := Equiv.swap idx0 i
      refine ⟨MvPolynomial.rename σ Q₀, (MvPolynomial.totalDegree_rename_le σ Q₀).trans hQ₀_deg,
        fun x ↦ ?_⟩
      rw [MvPolynomial.eval_rename]
      have hx_swap_mem : (x.1 ∘ σ) ∈ B_set := by
        rcases x.2 with ⟨z, hzB, hzx⟩
        refine ⟨z ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzB).2.1,
          fun a ↦ ?_⟩, by ext j; simp [Function.comp_apply, ← hzx]⟩
        rw [← (Finset.mem_filter.mp hzB).2.2 a]
        exact Finset.card_bij (fun j _ ↦ σ j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hk).2⟩, σ.apply_symm_apply k⟩)
      have hev := hQ₀_eval ⟨x.1 ∘ σ, hx_swap_mem⟩
      simpa [Function.comp_apply, σ] using hev
    choose R_i hR_i using hex_Ri
    let SmallExp := Fin t → Fin (s - 1)
    let smallBasis (u : SmallExp) (x : B_set) : F := ∏ i : Fin t, (x.1 i) ^ (u i).1
    have hmon_in_span : ∀ (k : ℕ) (m : Fin t →₀ ℕ),
        (m.sum fun _ e ↦ e) = k →
        ∃ c : SmallExp → F, ∀ x : B_set,
          MvPolynomial.eval x.1 (MvPolynomial.monomial m (1 : F)) =
            ∑ u : SmallExp, c u * smallBasis u x := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro m hm_sum
          by_cases hall_lt : ∀ i : Fin t, m i < s - 1
          · let u₀ : SmallExp := fun i ↦ ⟨m i, hall_lt i⟩
            refine ⟨fun u ↦ if u = u₀ then 1 else 0, fun x ↦ ?_⟩
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
            dsimp [smallBasis, u₀]
            refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi_not ↦ ?_)
            have hmi0 : m i = 0 := Finsupp.notMem_support_iff.mp hi_not
            rw [hmi0, pow_zero]
          · push Not at hall_lt
            obtain ⟨i₀, hi₀_ge⟩ := hall_lt
            let m' : Fin t →₀ ℕ := m - Finsupp.single i₀ (s - 1)
            have hm_split : m = Finsupp.single i₀ (s - 1) + m' := by
              ext j
              by_cases hj : j = i₀
              · subst hj; simp [m', Nat.add_sub_of_le hi₀_ge]
              · simp [m', hj]
            have hm'_sum : (m'.sum fun _ e ↦ e) = k - (s - 1) := by
              have hadd : (Finsupp.single i₀ (s - 1) + m').sum (fun _ e ↦ e) =
                  (s - 1) + (m'.sum fun _ e ↦ e) := by
                rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                  Finsupp.sum_single_index rfl]
              rw [← hm_split, hm_sum] at hadd
              omega
            let Poly_red : MvPolynomial (Fin t) F := R_i i₀ * MvPolynomial.monomial m' 1
            have hPoly_eval : ∀ x : B_set,
                MvPolynomial.eval x.1 (MvPolynomial.monomial m (1 : F)) =
                  MvPolynomial.eval x.1 Poly_red := by
              intro x
              rw [hm_split, ← one_mul (1 : F), ← MvPolynomial.monomial_mul_monomial, map_mul,
                MvPolynomial.X_pow_eq_monomial.symm, map_pow, MvPolynomial.eval_X]
              dsimp [Poly_red]
              rw [map_mul, (hR_i i₀).2 x]
            have hPoly_deg : ∀ μ ∈ Poly_red.support, (μ.sum fun _ e ↦ e) < k := by
              intro μ hμ
              have hle : (μ.sum fun _ e ↦ e) ≤ Poly_red.totalDegree :=
                Finset.le_sup (f := fun v : Fin t →₀ ℕ ↦ v.sum fun _ e ↦ e) hμ
              have htot : Poly_red.totalDegree ≤ (s - 2) + (k - (s - 1)) := by
                calc Poly_red.totalDegree
                  _ ≤ (R_i i₀).totalDegree + (MvPolynomial.monomial m' (1 : F)).totalDegree :=
                      MvPolynomial.totalDegree_mul _ _
                  _ ≤ (s - 2) + (k - (s - 1)) := by
                      refine Nat.add_le_add (hR_i i₀).1 ?_
                      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, hm'_sum]
              have hk_ge : s - 1 ≤ k := by
                rw [← hm_sum]
                have hsingle : m i₀ ≤ m.sum (fun _ e ↦ e) := by
                  by_cases h0 : m i₀ = 0
                  · omega
                  · exact Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
                      (Finsupp.mem_support_iff.mpr h0)
                omega
              omega
            have hex_μ : ∀ μ : Poly_red.support,
                ∃ c_μ : SmallExp → F, ∀ x : B_set,
                  MvPolynomial.eval x.1 (MvPolynomial.monomial μ.1 (1 : F)) =
                    ∑ u : SmallExp, c_μ u * smallBasis u x :=
              fun μ ↦ ih _ (hPoly_deg μ.1 μ.2) μ.1 rfl
            choose c_μ hc_μ using hex_μ
            refine ⟨fun u ↦ ∑ μ : Poly_red.support, Poly_red.coeff μ.1 * c_μ μ u, fun x ↦ ?_⟩
            have hsum_ev : MvPolynomial.eval x.1 Poly_red =
                ∑ μ ∈ Poly_red.support,
                  MvPolynomial.eval x.1 (MvPolynomial.monomial μ (Poly_red.coeff μ)) := by
              conv_lhs => rw [Poly_red.as_sum]
              rw [map_sum]
            rw [hPoly_eval x, hsum_ev, ← Finset.sum_attach Poly_red.support]
            have hterm : ∀ μ : Poly_red.support,
                MvPolynomial.eval x.1 (MvPolynomial.monomial μ.1 (Poly_red.coeff μ.1)) =
                  ∑ u : SmallExp, (Poly_red.coeff μ.1 * c_μ μ u) * smallBasis u x := by
              intro μ
              have hcm : MvPolynomial.monomial μ.1 (Poly_red.coeff μ.1) =
                  MvPolynomial.C (Poly_red.coeff μ.1) * MvPolynomial.monomial μ.1 1 := by
                rw [MvPolynomial.C_mul_monomial, mul_one]
              rw [hcm, map_mul, MvPolynomial.eval_C, hc_μ μ x, Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ by ring
            simp_rw [hterm, Finset.sum_mul]
            exact Finset.sum_comm
    have hall_f_in_span : ∀ f : B_set → F,
        ∃ c : SmallExp → F, ∀ x : B_set, f x = ∑ u : SmallExp, c u * smallBasis u x := by
      intro f
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      let f_ext : (Fin t → S) → F := fun z ↦
        if hz : (fun i ↦ (z i).1) ∈ B_set then f ⟨fun i ↦ (z i).1, hz⟩ else 0
      obtain ⟨P_f, _, hPf_eval⟩ :=
        (exists_unique_mvPolynomial_of_grid_fun hS_ne f_ext).exists
      have hex_m : ∀ m : P_f.support, ∃ c_m : SmallExp → F, ∀ x : B_set,
          MvPolynomial.eval x.1 (MvPolynomial.monomial m.1 (1 : F)) =
            ∑ u : SmallExp, c_m u * smallBasis u x :=
        fun m ↦ hmon_in_span _ m.1 rfl
      choose c_m hc_m using hex_m
      refine ⟨fun u ↦ ∑ m : P_f.support, P_f.coeff m.1 * c_m m u, fun x ↦ ?_⟩
      rcases x.2 with ⟨z, _, hzx⟩
      have hfx : f x = MvPolynomial.eval x.1 P_f := by
        have h1 := hPf_eval z
        have hgx : gridPointToFun z = x.1 := hzx
        rw [hgx] at h1
        have hf_ext_z : f_ext z = f x := by
          dsimp [f_ext]
          have hmem : (fun i ↦ (z i).1) ∈ B_set := by
            rw [show (fun i ↦ (z i).1) = x.1 from hzx]
            exact x.2
          simp only [hmem, ↓reduceDIte]
          congr 1; ext i; exact congrFun hzx i
        rw [← hf_ext_z, ← h1]
      have hsum_ev_f : MvPolynomial.eval x.1 P_f =
          ∑ m ∈ P_f.support,
            MvPolynomial.eval x.1 (MvPolynomial.monomial m (P_f.coeff m)) := by
        conv_lhs => rw [P_f.as_sum]
        rw [map_sum]
      rw [hfx, hsum_ev_f, ← Finset.sum_attach P_f.support]
      have hterm : ∀ m : P_f.support,
          MvPolynomial.eval x.1 (MvPolynomial.monomial m.1 (P_f.coeff m.1)) =
            ∑ u : SmallExp, (P_f.coeff m.1 * c_m m u) * smallBasis u x := by
        intro m
        have hcm : MvPolynomial.monomial m.1 (P_f.coeff m.1) =
            MvPolynomial.C (P_f.coeff m.1) * MvPolynomial.monomial m.1 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hcm, map_mul, MvPolynomial.eval_C, hc_m m x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
      simp_rw [hterm, Finset.sum_mul]
      exact Finset.sum_comm
    have hcard_lt : Fintype.card SmallExp < Fintype.card B_set := by
      have hc1 : Fintype.card SmallExp = (s - 1) ^ t := by
        dsimp [SmallExp]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hc2 : Fintype.card B_set = (balancedSet S t).card := by
        rw [← Fintype.card_congr (balancedEquivSet S t)]
        simp
      rw [hc1, hc2]
      exact card_balancedSet_cube_gt hs
    let M_B := Fintype.card B_set
    let eB : Fin M_B ≃ B_set := (Fintype.equivFin B_set).symm
    let eSmall : Fin (Fintype.card SmallExp) ≃ SmallExp := (Fintype.equivFin SmallExp).symm
    have hno_span : ∀ (n : ℕ) {k : ℕ}, k < n →
        ∀ v : Fin k → Fin n → F, ∃ η : Fin n → F, ∀ c : Fin k → F, η ≠ ∑ i : Fin k, c i • v i := by
      intro n
      induction n with
      | zero => intro k hk; omega
      | succ n ih_n =>
          intro k hk v
          rcases k with _ | k
          · refine ⟨fun _ ↦ 1, fun c h ↦ ?_⟩
            have h0 := congrFun h 0
            simp at h0
          · by_cases hall0 : ∀ i : Fin (k + 1), v i 0 = 0
            · refine ⟨Fin.cons 1 0, fun c h ↦ ?_⟩
              have h0 := congrFun h 0
              simp [Finset.sum_apply, hall0] at h0
            · push Not at hall0
              obtain ⟨i₀, hi₀⟩ := hall0
              let v' : Fin k → Fin n → F := fun j r ↦
                v (i₀.succAbove j) r.succ - (v (i₀.succAbove j) 0 / v i₀ 0) * v i₀ r.succ
              obtain ⟨η_tail, hη_tail⟩ := ih_n (Nat.lt_of_succ_lt_succ hk) v'
              refine ⟨Fin.cons 0 η_tail, fun c h ↦ ?_⟩
              have h0 := congrFun h 0
              rw [Fin.sum_univ_succAbove _ i₀] at h0
              simp only [Fin.cons_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul] at h0
              have hci₀ :
                  c i₀ = -(∑ j : Fin k, c (i₀.succAbove j) * v (i₀.succAbove j) 0) / v i₀ 0 := by
                apply eq_div_of_mul_eq hi₀
                linear_combination -h0
              refine hη_tail (fun j ↦ c (i₀.succAbove j)) ?_
              ext r
              have hr := congrFun h r.succ
              rw [Fin.sum_univ_succAbove _ i₀] at hr
              simp only [Fin.cons_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, hci₀] at hr
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v']
              rw [hr]
              simp_rw [mul_sub, Finset.sum_sub_distrib]
              have hmul : (∑ j : Fin k, c (i₀.succAbove j) *
                  (v (i₀.succAbove j) 0 / v i₀ 0 * v i₀ r.succ)) =
                  ((∑ j : Fin k, c (i₀.succAbove j) * v (i₀.succAbove j) 0) / v i₀ 0) *
                    v i₀ r.succ := by
                simp_rw [div_eq_mul_inv]
                rw [Finset.sum_mul, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hmul]
              ring
    obtain ⟨η, hη_not⟩ := hno_span M_B hcard_lt (fun j col ↦ smallBasis (eSmall j) (eB col))
    obtain ⟨c₀, hc₀⟩ := hall_f_in_span (η ∘ eB.symm)
    refine hη_not (c₀ ∘ eSmall) ?_
    ext col
    have h1 := hc₀ (eB col)
    rw [← Equiv.sum_comp eSmall] at h1
    simpa [Finset.sum_apply] using h1

end Papers.arxiv_2305_04983
