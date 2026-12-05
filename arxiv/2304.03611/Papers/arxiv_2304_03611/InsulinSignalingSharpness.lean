module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
   Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
   Kinetic Systems", arXiv:2304.03611, https://arxiv.org/abs/2304.03611. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03611.CarbonCycleModels

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
Kinetic Systems", arXiv:2304.03611, https://arxiv.org/abs/2304.03611. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2304_03611/README.md.
-/

/-!
# Sharpness of Independent Subnetwork Variation Bounds (Example 5.3.4)

Formalization of **Example 5.3.4** (*The example of metabolic insulin signaling in healthy cells*)
from Section 5.3 of Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, and Lauro L.
Fontanil, *Absolute Concentration Robustness in Rank-One Kinetic Systems* (`arXiv:2304.03611`):

1. **`insulin_fid_and_coarsening_sharpness`**:
   For any 20-species network `(N, K)` (`m = 20`, `m_ACR = 8`) equipped with a 10-component
   finest independent decomposition `D_fid : N.ReactionDecomposition (Fin 10)` (with one-species
   ACR components `N₂, N₁₀` having `m' = 1`, `m'_{ACR} = 1` and components `N₃, …, N₉` having
   `m'_{ACR} = 0`) and an independent coarsening `D_AB : N.ReactionDecomposition Bool` into
   `N_A` (`m' = 13`, `m'_{ACR} = 8`) and `N_B` (`m'_{ACR} = 0`), every inequality in Propositions
   5.3.2 and 5.3.3 is sharp:
   - `v_+(N, K) = 3/5`;
   - for `i ∈ {3, …, 9}`: `v_+(N, K) = 3/5 < 1 = v_+(N_i, K_i) = ṽ_+(N_i, K_i)`;
   - for `i ∈ {2, 10}`: `v_+(N_i, K_i) = 0 < 3/5 = v_+(N, K) < 19/20 = ṽ_+(N_i, K_i)` and
     `ṽ_+(N_i, K_i) - v_+(N_i, K_i) = (m - m') / m = 19/20` (upper bound in Proposition 5.3.2(ii));
   - for `N_A`: `v_+(N_A, K_A) = 5/13 < 3/5 = v_+(N, K) = ṽ_+(N_A, K_A)` (equality in
     Proposition 5.3.3);
   - for `N_B`: `v_+(N, K) = 3/5 < 1 = v_+(N_B, K_B) = ṽ_+(N_B, K_B)` (attaining `0` in
     Proposition 5.3.2(ii)).
2. **`sharpnessWitness20` & `sharpnessWitness20_nonempty_and_numACR`**:
   Explicit 20-species mass-action kinetic realization with independent 10-component decomposition
   and independent `N_A ∪ N_B` coarsening proving that all hypotheses of
   `insulin_fid_and_coarsening_sharpness` are jointly inhabited.
-/

public section

open Finset Function Dynamics

namespace Papers.arxiv_2304_03611

section SharpnessTheorem

/-- **Example 5.3.4 (Sharpness of Propositions 5.3.2 and 5.3.3)**:
On a 20-species kinetic system `(N, K)` (`m = 20`, `m_ACR = 8`) with an independent 10-component
decomposition `D_fid` (`N₂, N₁₀` having `m' = 1, m'_{ACR} = 1`; `N₃, …, N₉` having `m'_{ACR} = 0`)
and an independent binary coarsening `D_AB` into `N_A` (`m' = 13, m'_{ACR} = 8`) and `N_B`
(`m'_{ACR} = 0`), every inequality in Propositions 5.3.2 and 5.3.3 attains equality. -/
theorem insulin_fid_and_coarsening_sharpness
    {N : ReactionNetwork (Fin 20)} {K : (Fin 20 → ℝ) → ↥N.reactions → ℝ}
    (D_fid : N.ReactionDecomposition (Fin 10)) (_hInd_fid : D_fid.IsIndependent)
    (D_AB : N.ReactionDecomposition Bool) (_hInd_AB : D_AB.IsIndependent)
    (_hne : (N.posEquilibria K).Nonempty)
    (hm_acr : N.numACRSpecies K = 8)
    (K_fid : (i : Fin 10) → (ReactionNetwork.ActiveSpecies (D_fid.part i) → ℝ) →
      ↥(N.nonEmbeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)).reactions → ℝ)
    (K_AB : (b : Bool) → (ReactionNetwork.ActiveSpecies (D_AB.part b) → ℝ) →
      ↥(N.nonEmbeddedSubnetwork (D_AB.part b) (D_AB.subset b) (D_AB.nonempty b)).reactions → ℝ)
    (hdep_fid : ∀ (i : Fin 10) (x y : Fin 20 → ℝ),
      (∀ s ∈ ReactionNetwork.activeSpeciesSet (D_fid.part i), x s = y s) →
      (fun r : ↥(N.embeddedSubnetwork (D_fid.part i) (D_fid.subset i)
        (D_fid.nonempty i)).reactions ↦ K x ⟨r.1, D_fid.subset i r.2⟩) =
      (fun r : ↥(N.embeddedSubnetwork (D_fid.part i) (D_fid.subset i)
        (D_fid.nonempty i)).reactions ↦ K y ⟨r.1, D_fid.subset i r.2⟩))
    (hmatch_fid : ∀ (i : Fin 10) (x : Fin 20 → ℝ)
      (r : ↥(N.embeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)).reactions),
      K x ⟨r.1, D_fid.subset i r.2⟩ = K_fid i (fun s ↦ x s.1)
        ⟨(ReactionNetwork.restrictComplex (D_fid.part i) r.1.1,
          ReactionNetwork.restrictComplex (D_fid.part i) r.1.2),
          (N.mem_nonEmbeddedSubnetwork_reactions (D_fid.subset i) (D_fid.nonempty i)).mpr
            ⟨r.1, r.2, rfl⟩⟩)
    (hdep_AB : ∀ (b : Bool) (x y : Fin 20 → ℝ),
      (∀ s ∈ ReactionNetwork.activeSpeciesSet (D_AB.part b), x s = y s) →
      (fun r : ↥(N.embeddedSubnetwork (D_AB.part b) (D_AB.subset b) (D_AB.nonempty b)).reactions ↦
        K x ⟨r.1, D_AB.subset b r.2⟩) =
      (fun r : ↥(N.embeddedSubnetwork (D_AB.part b) (D_AB.subset b) (D_AB.nonempty b)).reactions ↦
        K y ⟨r.1, D_AB.subset b r.2⟩))
    (hmatch_AB : ∀ (b : Bool) (x : Fin 20 → ℝ)
      (r : ↥(N.embeddedSubnetwork (D_AB.part b) (D_AB.subset b) (D_AB.nonempty b)).reactions),
      K x ⟨r.1, D_AB.subset b r.2⟩ = K_AB b (fun s ↦ x s.1)
        ⟨(ReactionNetwork.restrictComplex (D_AB.part b) r.1.1,
          ReactionNetwork.restrictComplex (D_AB.part b) r.1.2),
          (N.mem_nonEmbeddedSubnetwork_reactions (D_AB.subset b) (D_AB.nonempty b)).mpr
            ⟨r.1, r.2, rfl⟩⟩)
    (hcard_fid_one : ∀ i ∈ ({1, 9} : Finset (Fin 10)),
      Nat.card (ReactionNetwork.ActiveSpecies (D_fid.part i)) = 1)
    (hacr_fid_one : ∀ i ∈ ({1, 9} : Finset (Fin 10)),
      let _ : Fintype (ReactionNetwork.ActiveSpecies (D_fid.part i)) := Fintype.ofFinite _
      (N.nonEmbeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)).numACRSpecies
        (K_fid i) = 1)
    (hacr_fid_zero : ∀ i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)),
      let _ : Fintype (ReactionNetwork.ActiveSpecies (D_fid.part i)) := Fintype.ofFinite _
      (N.nonEmbeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)).numACRSpecies
        (K_fid i) = 0)
    (hcard_A : Nat.card (ReactionNetwork.ActiveSpecies (D_AB.part false)) = 13)
    (hacr_A :
      let _ : Fintype (ReactionNetwork.ActiveSpecies (D_AB.part false)) := Fintype.ofFinite _
      (N.nonEmbeddedSubnetwork (D_AB.part false) (D_AB.subset false)
        (D_AB.nonempty false)).numACRSpecies (K_AB false) = 8)
    (hacr_B :
      let _ : Fintype (ReactionNetwork.ActiveSpecies (D_AB.part true)) := Fintype.ofFinite _
      (N.nonEmbeddedSubnetwork (D_AB.part true) (D_AB.subset true)
        (D_AB.nonempty true)).numACRSpecies (K_AB true) = 0) :
    equilibriaVariation N K = 3 / 5 ∧
    (∀ i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)),
      let N_i := N.embeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)
      let N_i_non := N.nonEmbeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)
      let _ : Fintype (ReactionNetwork.ActiveSpecies (D_fid.part i)) := Fintype.ofFinite _
      equilibriaVariation N K < equilibriaVariation N_i_non (K_fid i) ∧
      equilibriaVariation N_i_non (K_fid i) = 1 ∧
      equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) = 1) ∧
    (∀ i ∈ ({1, 9} : Finset (Fin 10)),
      let N_i := N.embeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)
      let N_i_non := N.nonEmbeddedSubnetwork (D_fid.part i) (D_fid.subset i) (D_fid.nonempty i)
      let _ : Fintype (ReactionNetwork.ActiveSpecies (D_fid.part i)) := Fintype.ofFinite _
      equilibriaVariation N_i_non (K_fid i) = 0 ∧
      0 < equilibriaVariation N K ∧
      equilibriaVariation N K <
        equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) ∧
      equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) = 19 / 20 ∧
      equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) -
        equilibriaVariation N_i_non (K_fid i) =
        ((N.numSpecies : ℝ) - (N_i_non.numSpecies : ℝ)) / (N.numSpecies : ℝ)) ∧
    (let N_A := N.embeddedSubnetwork (D_AB.part false) (D_AB.subset false) (D_AB.nonempty false)
     let N_A_non :=
       N.nonEmbeddedSubnetwork (D_AB.part false) (D_AB.subset false) (D_AB.nonempty false)
     let _ : Fintype (ReactionNetwork.ActiveSpecies (D_AB.part false)) := Fintype.ofFinite _
     equilibriaVariation N_A_non (K_AB false) = 5 / 13 ∧
     equilibriaVariation N_A_non (K_AB false) < equilibriaVariation N K ∧
     equilibriaVariation N_A (fun x r ↦ K x ⟨r.1, D_AB.subset false r.2⟩) =
       equilibriaVariation N K) ∧
    (let N_B := N.embeddedSubnetwork (D_AB.part true) (D_AB.subset true) (D_AB.nonempty true)
     let N_B_non :=
       N.nonEmbeddedSubnetwork (D_AB.part true) (D_AB.subset true) (D_AB.nonempty true)
     let _ : Fintype (ReactionNetwork.ActiveSpecies (D_AB.part true)) := Fintype.ofFinite _
     equilibriaVariation N K < equilibriaVariation N_B_non (K_AB true) ∧
     equilibriaVariation N_B_non (K_AB true) = 1 ∧
     equilibriaVariation N_B (fun x r ↦ K x ⟨r.1, D_AB.subset true r.2⟩) = 1) := by
  have hm20 : N.numSpecies = 20 := by simp
  have hvN : equilibriaVariation N K = 3 / 5 := by
    rw [equilibriaVariation_def, hm20, hm_acr]; norm_num
  refine ⟨hvN, ?_, ?_, ?_, ?_⟩
  · intro i hi N_i N_i_non instF
    have hacr_eq : N_i.numACRSpecies (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) =
        N_i_non.numACRSpecies (K_fid i) :=
      (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N (D_fid.part i) (D_fid.subset i)
        (D_fid.nonempty i) _ (K_fid i) (hdep_fid i) (hmatch_fid i)).2
    have h0 : N_i_non.numACRSpecies (K_fid i) = 0 := by
      simpa using hacr_fid_zero i hi
    have hv_non : equilibriaVariation N_i_non (K_fid i) = 1 := by
      rw [equilibriaVariation_def, h0]
      have hm_pos : (0 : ℝ) < N_i_non.numSpecies := by exact_mod_cast N_i_non.numSpecies_pos
      rw [Nat.cast_zero, sub_zero, div_self hm_pos.ne']
    have hv_emb : equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) = 1 := by
      rw [equilibriaVariation_def, hacr_eq, h0]
      have hm_i : N_i.numSpecies = 20 := by simp [N_i]
      rw [hm_i]; norm_num
    refine ⟨?_, hv_non, hv_emb⟩
    rw [hvN, hv_non]; norm_num
  · intro i hi N_i N_i_non instF
    have hacr_eq : N_i.numACRSpecies (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) =
        N_i_non.numACRSpecies (K_fid i) :=
      (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N (D_fid.part i) (D_fid.subset i)
        (D_fid.nonempty i) _ (K_fid i) (hdep_fid i) (hmatch_fid i)).2
    have h1 : N_i_non.numACRSpecies (K_fid i) = 1 := by
      simpa using hacr_fid_one i hi
    have hm1 : N_i_non.numSpecies = 1 := by
      rw [ReactionNetwork.numSpecies_def, ← Nat.card_eq_fintype_card]
      exact hcard_fid_one i hi
    have hv_non : equilibriaVariation N_i_non (K_fid i) = 0 := by
      rw [equilibriaVariation_def, hm1, h1]; norm_num
    have hv_emb : equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) = 19 / 20 := by
      rw [equilibriaVariation_def, hacr_eq, h1]
      have hm_i : N_i.numSpecies = 20 := by simp [N_i]
      rw [hm_i]; norm_num
    refine ⟨hv_non, ?_, ?_, hv_emb, ?_⟩
    · rw [hvN]; norm_num
    · rw [hvN, hv_emb]; norm_num
    · rw [hv_emb, hv_non, hm20, hm1]; norm_num
  · intro N_A N_A_non instF
    have hacr_eq : N_A.numACRSpecies (fun x r ↦ K x ⟨r.1, D_AB.subset false r.2⟩) =
        N_A_non.numACRSpecies (K_AB false) :=
      (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N (D_AB.part false) (D_AB.subset false)
        (D_AB.nonempty false) _ (K_AB false) (hdep_AB false) (hmatch_AB false)).2
    have h8 : N_A_non.numACRSpecies (K_AB false) = 8 := by
      simpa using hacr_A
    have hm13 : N_A_non.numSpecies = 13 := by
      rw [ReactionNetwork.numSpecies_def, ← Nat.card_eq_fintype_card]
      exact hcard_A
    have hv_non : equilibriaVariation N_A_non (K_AB false) = 5 / 13 := by
      rw [equilibriaVariation_def, hm13, h8]; norm_num
    have hv_emb : equilibriaVariation N_A (fun x r ↦ K x ⟨r.1, D_AB.subset false r.2⟩) =
        equilibriaVariation N K := by
      rw [hvN, equilibriaVariation_def, hacr_eq, h8]
      have hm_A : N_A.numSpecies = 20 := by simp [N_A]
      rw [hm_A]; norm_num
    refine ⟨hv_non, ?_, hv_emb⟩
    rw [hv_non, hvN]; norm_num
  · intro N_B N_B_non instF
    have hacr_eq : N_B.numACRSpecies (fun x r ↦ K x ⟨r.1, D_AB.subset true r.2⟩) =
        N_B_non.numACRSpecies (K_AB true) :=
      (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N (D_AB.part true) (D_AB.subset true)
        (D_AB.nonempty true) _ (K_AB true) (hdep_AB true) (hmatch_AB true)).2
    have h0 : N_B_non.numACRSpecies (K_AB true) = 0 := by
      simpa using hacr_B
    have hv_non : equilibriaVariation N_B_non (K_AB true) = 1 := by
      rw [equilibriaVariation_def, h0]
      have hm_pos : (0 : ℝ) < N_B_non.numSpecies := by exact_mod_cast N_B_non.numSpecies_pos
      rw [Nat.cast_zero, sub_zero, div_self hm_pos.ne']
    have hv_emb : equilibriaVariation N_B (fun x r ↦ K x ⟨r.1, D_AB.subset true r.2⟩) = 1 := by
      rw [equilibriaVariation_def, hacr_eq, h0]
      have hm_B : N_B.numSpecies = 20 := by simp [N_B]
      rw [hm_B]; norm_num
    refine ⟨?_, hv_non, hv_emb⟩
    rw [hvN, hv_non]; norm_num

end SharpnessTheorem

section ConcreteWitness20

/-- Unit complex vector `e_s : Fin 20 → ℕ`. -/
def unit20 (s : Fin 20) : Fin 20 → ℕ := fun j ↦ if j = s then 1 else 0

/-- Two-species complex `2 e_s : Fin 20 → ℕ`. -/
def two20 (s : Fin 20) : Fin 20 → ℕ := fun j ↦ if j = s then 2 else 0

/-- Two-reaction ACR pair `{0 → e_s, 2 e_s → e_s}` on species `s : Fin 20`. -/
def acrPair20 (s : Fin 20) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  {(0, unit20 s), (two20 s, unit20 s)}

/-- Two-reaction reversible exchange pair `{e_a → e_b, e_b → e_a}` on species `a, b : Fin 20`. -/
def revPair20 (a b : Fin 20) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  {(unit20 a, unit20 b), (unit20 b, unit20 a)}

/-- Reaction set for the `i`-th FID component (`i : Fin 10`) of the 20-species witness:
- `i = 0` (`N₁`): ACR pairs on `{0..5}` and reversible chain on `{6..10}` (11 active species);
- `i = 1` (`N₂`): ACR pair on `{11}` (1 active species);
- `i = 2..8` (`N₃..N₉`): reversible chain `10 ⇄ 13 ⇄ 14 ⇄ 15 ⇄ 16 ⇄ 17 ⇄ 18 ⇄ 19`;
- `i = 9` (`N₁₀`): ACR pair on `{12}` (1 active species). -/
def witness20FidPart (i : Fin 10) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  match i with
  | 0 =>
    acrPair20 0 ∪ acrPair20 1 ∪ acrPair20 2 ∪ acrPair20 3 ∪ acrPair20 4 ∪ acrPair20 5 ∪
      revPair20 6 7 ∪ revPair20 7 8 ∪ revPair20 8 9 ∪ revPair20 9 10
  | 1 => acrPair20 11
  | 2 => revPair20 10 13
  | 3 => revPair20 13 14
  | 4 => revPair20 14 15
  | 5 => revPair20 15 16
  | 6 => revPair20 16 17
  | 7 => revPair20 17 18
  | 8 => revPair20 18 19
  | 9 => acrPair20 12

/-- Reaction set for the binary coarsening `N_A` (`false`) and `N_B` (`true`). -/
def witness20ABPart (b : Bool) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  match b with
  | false => witness20FidPart 0 ∪ witness20FidPart 1 ∪ witness20FidPart 9
  | true =>
    witness20FidPart 2 ∪ witness20FidPart 3 ∪ witness20FidPart 4 ∪ witness20FidPart 5 ∪
      witness20FidPart 6 ∪ witness20FidPart 7 ∪ witness20FidPart 8

/-- Full reaction set of the 20-species sharpness witness. -/
def witness20Reactions : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  witness20ABPart false ∪ witness20ABPart true

private lemma unit20_ne_zero (s : Fin 20) : unit20 s ≠ 0 := by
  intro h
  have := congrFun h s
  simp [unit20] at this

private lemma two20_ne_zero (s : Fin 20) : two20 s ≠ 0 := by
  intro h
  have := congrFun h s
  simp [two20] at this

private lemma unit20_ne_two20 (s t : Fin 20) : unit20 s ≠ two20 t := by
  intro h
  have := congrFun h s
  simp only [unit20, two20, ite_true] at this
  split_ifs at this; omega

private lemma unit20_injective : Function.Injective unit20 := by
  intro a b h
  have := congrFun h a
  simp only [unit20, ite_true] at this
  split_ifs at this with hba
  exact hba

private lemma two20_injective : Function.Injective two20 := by
  intro a b h
  have := congrFun h a
  simp only [two20, ite_true] at this
  split_ifs at this with hba
  exact hba

private lemma acrPair20_disjoint_revPair20 (s a b : Fin 20) :
    Disjoint (acrPair20 s) (revPair20 a b) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [acrPair20, revPair20, mem_insert, mem_singleton, Prod.ext_iff] at hr1 hr2
  rcases hr1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hr2 with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact unit20_ne_zero a (h2.symm.trans h1)
  · exact unit20_ne_zero b (h2.symm.trans h1)
  · exact unit20_ne_two20 a s (h2.symm.trans h1)
  · exact unit20_ne_two20 b s (h2.symm.trans h1)

private lemma acrPair20_disjoint {s t : Fin 20} (hst : s ≠ t) :
    Disjoint (acrPair20 s) (acrPair20 t) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [acrPair20, mem_insert, mem_singleton, Prod.ext_iff] at hr1 hr2
  rcases hr1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hst (unit20_injective (h2.symm.trans h4))
  · exact two20_ne_zero t (h3.symm.trans h1)
  · exact two20_ne_zero s (h1.symm.trans h3)
  · exact hst (two20_injective (h1.symm.trans h3))

private lemma revPair20_disjoint {a b c d : Fin 20}
    (h1 : (a, b) ≠ (c, d)) (h2 : (a, b) ≠ (d, c)) :
    Disjoint (revPair20 a b) (revPair20 c d) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [revPair20, mem_insert, mem_singleton, Prod.ext_iff] at hr1 hr2
  rcases hr1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hr2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact h1 (Prod.ext (unit20_injective (ha.symm.trans hc)) (unit20_injective (hb.symm.trans hd)))
  · exact h2 (Prod.ext (unit20_injective (ha.symm.trans hc)) (unit20_injective (hb.symm.trans hd)))
  · exact h2 (Prod.ext (unit20_injective (hb.symm.trans hd)) (unit20_injective (ha.symm.trans hc)))
  · exact h1 (Prod.ext (unit20_injective (hb.symm.trans hd)) (unit20_injective (ha.symm.trans hc)))

/-- The 8 ACR species `{0, 1, 2, 3, 4, 5, 11, 12}` in `sharpnessWitness20`. -/
def acrSpecies20 : Finset (Fin 20) := {0, 1, 2, 3, 4, 5, 11, 12}

private lemma mem_witness20Reactions_cases {r : (Fin 20 → ℕ) × (Fin 20 → ℕ)}
    (hr : r ∈ witness20Reactions) :
    (∃ s ∈ acrSpecies20, r ∈ acrPair20 s) ∨ (∃ a b, a ≠ b ∧ r ∈ revPair20 a b) := by
  simp only [witness20Reactions, witness20ABPart, witness20FidPart, Finset.mem_union] at hr
  rcases hr with (((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h67) | h78) | h89) | h910) |
    h11) | h12) | ((((((h1013 | h1314) | h1415) | h1516) | h1617) | h1718) | h1819)
  · exact Or.inl ⟨0, by simp [acrSpecies20], h0⟩
  · exact Or.inl ⟨1, by simp [acrSpecies20], h1⟩
  · exact Or.inl ⟨2, by simp [acrSpecies20], h2⟩
  · exact Or.inl ⟨3, by simp [acrSpecies20], h3⟩
  · exact Or.inl ⟨4, by simp [acrSpecies20], h4⟩
  · exact Or.inl ⟨5, by simp [acrSpecies20], h5⟩
  · exact Or.inr ⟨6, 7, by decide, h67⟩
  · exact Or.inr ⟨7, 8, by decide, h78⟩
  · exact Or.inr ⟨8, 9, by decide, h89⟩
  · exact Or.inr ⟨9, 10, by decide, h910⟩
  · exact Or.inl ⟨11, by simp [acrSpecies20], h11⟩
  · exact Or.inl ⟨12, by simp [acrSpecies20], h12⟩
  · exact Or.inr ⟨10, 13, by decide, h1013⟩
  · exact Or.inr ⟨13, 14, by decide, h1314⟩
  · exact Or.inr ⟨14, 15, by decide, h1415⟩
  · exact Or.inr ⟨15, 16, by decide, h1516⟩
  · exact Or.inr ⟨16, 17, by decide, h1617⟩
  · exact Or.inr ⟨17, 18, by decide, h1718⟩
  · exact Or.inr ⟨18, 19, by decide, h1819⟩

private lemma unit20_nonisolated (s : Fin 20) :
    ∃ z, (unit20 s, z) ∈ witness20Reactions ∨ (z, unit20 s) ∈ witness20Reactions := by
  have hmem : ∀ {p : (Fin 20 → ℕ) × (Fin 20 → ℕ)},
      (p ∈ acrPair20 0 ∨ p ∈ acrPair20 1 ∨ p ∈ acrPair20 2 ∨ p ∈ acrPair20 3 ∨
       p ∈ acrPair20 4 ∨ p ∈ acrPair20 5 ∨ p ∈ acrPair20 11 ∨ p ∈ acrPair20 12 ∨
       p ∈ revPair20 6 7 ∨ p ∈ revPair20 7 8 ∨ p ∈ revPair20 8 9 ∨ p ∈ revPair20 9 10 ∨
       p ∈ revPair20 10 13 ∨ p ∈ revPair20 13 14 ∨ p ∈ revPair20 14 15 ∨ p ∈ revPair20 15 16 ∨
       p ∈ revPair20 16 17 ∨ p ∈ revPair20 17 18 ∨ p ∈ revPair20 18 19) →
      p ∈ witness20Reactions := by
    intro p hp
    simp only [witness20Reactions, witness20ABPart, witness20FidPart, Finset.mem_union]
    tauto
  fin_cases s
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 7, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 8, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 9, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 10, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 13, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨0, Or.inr (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 14, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 15, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 16, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 17, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 18, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 19, Or.inl (hmem (by simp [revPair20]))⟩
  · exact ⟨unit20 18, Or.inl (hmem (by simp [revPair20]))⟩

private lemma two20_nonisolated {s : Fin 20} (hs : s ∈ acrSpecies20) :
    ∃ z, (two20 s, z) ∈ witness20Reactions ∨ (z, two20 s) ∈ witness20Reactions := by
  have hmem : ∀ {p : (Fin 20 → ℕ) × (Fin 20 → ℕ)},
      (p ∈ acrPair20 0 ∨ p ∈ acrPair20 1 ∨ p ∈ acrPair20 2 ∨ p ∈ acrPair20 3 ∨
       p ∈ acrPair20 4 ∨ p ∈ acrPair20 5 ∨ p ∈ acrPair20 11 ∨ p ∈ acrPair20 12) →
      p ∈ witness20Reactions := by
    intro p hp
    simp only [witness20Reactions, witness20ABPart, witness20FidPart, Finset.mem_union]
    tauto
  simp only [acrSpecies20, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨unit20 0, Or.inl (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 1, Or.inl (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 2, Or.inl (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 3, Or.inl (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 4, Or.inl (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 5, Or.inl (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 11, Or.inl (hmem (by simp [acrPair20]))⟩
  · exact ⟨unit20 12, Or.inl (hmem (by simp [acrPair20]))⟩

private lemma witness20Reactions_subset {r : (Fin 20 → ℕ) × (Fin 20 → ℕ)}
    (hr : r ∈ witness20Reactions) :
    r.1 ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) ∧
    r.2 ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) := by
  have hu : ∀ s, unit20 s ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) :=
    fun s ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))
  have ht : ∀ s ∈ acrSpecies20,
      two20 s ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) :=
    fun s hs ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
  have h0 : (0 : Fin 20 → ℕ) ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) :=
    Finset.mem_insert_self _ _
  rcases mem_witness20Reactions_cases hr with ⟨s, hs, hrs⟩ | ⟨a, b, _, hab⟩
  · simp only [acrPair20, mem_insert, mem_singleton] at hrs
    rcases hrs with rfl | rfl
    · exact ⟨h0, hu s⟩
    · exact ⟨ht s hs, hu s⟩
  · simp only [revPair20, mem_insert, mem_singleton] at hab
    rcases hab with rfl | rfl
    · exact ⟨hu a, hu b⟩
    · exact ⟨hu b, hu a⟩

/-- Concrete 20-species mass-action network witnessing Example 5.3.4 (`m = 20`, `rank = 19`). -/
def sharpnessWitness20 : ReactionNetwork (Fin 20) where
  complexes := insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20)
  reactions := witness20Reactions
  complexes_nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  reactions_subset := fun _ hr ↦ witness20Reactions_subset hr
  loopless := by
    intro y _ hy
    rcases mem_witness20Reactions_cases hy with ⟨s, _, hs⟩ | ⟨a, b, hab, hrev⟩
    · simp only [acrPair20, mem_insert, mem_singleton, Prod.ext_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact unit20_ne_zero s (h2.symm.trans h1)
      · exact unit20_ne_two20 s s (h2.symm.trans h1)
    · simp only [revPair20, mem_insert, mem_singleton, Prod.ext_iff] at hrev
      rcases hrev with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (unit20_injective (h1.symm.trans h2))
      · exact hab (unit20_injective (h2.symm.trans h1))
  no_isolated := by
    intro y hy
    have hu : ∀ s, unit20 s ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) :=
      fun s ↦ Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hy
    rcases hy with rfl | ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
    · refine ⟨unit20 0, hu 0, Or.inl ?_⟩
      simp [witness20Reactions, witness20ABPart, witness20FidPart, acrPair20]
    · obtain ⟨z, hz⟩ := unit20_nonisolated s
      have hz_mem : z ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) := by
        rcases hz with h | h
        · exact (witness20Reactions_subset h).2
        · exact (witness20Reactions_subset h).1
      exact ⟨z, hz_mem, hz⟩
    · obtain ⟨z, hz⟩ := two20_nonisolated hs
      have hz_mem : z ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) := by
        rcases hz with h | h
        · exact (witness20Reactions_subset h).2
        · exact (witness20Reactions_subset h).1
      exact ⟨z, hz_mem, hz⟩

/-- Unit-rate mass-action kinetics on `sharpnessWitness20`. -/
def sharpnessWitness20Kinetics : MassActionKinetics sharpnessWitness20 where
  rateConst := fun _ ↦ 1
  rateConst_pos := fun _ ↦ one_pos

private lemma witness20FidPart_zero_disjoint {i : Fin 10} (hi : i ≠ 0) :
    Disjoint (witness20FidPart 0) (witness20FidPart i) := by
  have hp : ∀ s t, s ≠ t → Disjoint (acrPair20 s) (acrPair20 t) := fun _ _ h ↦ acrPair20_disjoint h
  have hr : ∀ a b c d, (a, b) ≠ (c, d) → (a, b) ≠ (d, c) →
      Disjoint (revPair20 a b) (revPair20 c d) := fun _ _ _ _ h1 h2 ↦ revPair20_disjoint h1 h2
  have har : ∀ s a b, Disjoint (acrPair20 s) (revPair20 a b) := acrPair20_disjoint_revPair20
  fin_cases i
  · exact absurd rfl hi
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp _ _ (by decide), hp _ _ (by decide)⟩, hp _ _ (by decide)⟩,
      hp _ _ (by decide)⟩, hp _ _ (by decide)⟩, hp _ _ (by decide)⟩, (har _ _ _).symm⟩,
      (har _ _ _).symm⟩, (har _ _ _).symm⟩, (har _ _ _).symm⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨har _ _ _, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩,
      har _ _ _⟩, hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩,
      hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨har _ _ _, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩,
      har _ _ _⟩, hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩,
      hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨har _ _ _, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩,
      har _ _ _⟩, hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩,
      hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨har _ _ _, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩,
      har _ _ _⟩, hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩,
      hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨har _ _ _, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩,
      har _ _ _⟩, hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩,
      hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨har _ _ _, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩,
      har _ _ _⟩, hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩,
      hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨har _ _ _, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩, har _ _ _⟩,
      har _ _ _⟩, hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩,
      hr _ _ _ _ (by decide) (by decide)⟩, hr _ _ _ _ (by decide) (by decide)⟩
  · simp only [witness20FidPart, Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp _ _ (by decide), hp _ _ (by decide)⟩, hp _ _ (by decide)⟩,
      hp _ _ (by decide)⟩, hp _ _ (by decide)⟩, hp _ _ (by decide)⟩, (har _ _ _).symm⟩,
      (har _ _ _).symm⟩, (har _ _ _).symm⟩, (har _ _ _).symm⟩

/-- The 10-component FID reaction decomposition `D_fid` of `sharpnessWitness20`. -/
def sharpnessWitness20Fid : sharpnessWitness20.ReactionDecomposition (Fin 10) where
  part := witness20FidPart
  subset := by
    intro i r hr
    change r ∈ witness20ABPart false ∪ witness20ABPart true
    simp only [witness20ABPart, Finset.mem_union]
    fin_cases i <;> tauto
  nonempty := by
    intro i
    fin_cases i
    · exact ⟨(0, unit20 0), by simp [witness20FidPart, acrPair20]⟩
    · exact ⟨(0, unit20 11), by simp [witness20FidPart, acrPair20]⟩
    · exact ⟨(unit20 10, unit20 13), by simp [witness20FidPart, revPair20]⟩
    · exact ⟨(unit20 13, unit20 14), by simp [witness20FidPart, revPair20]⟩
    · exact ⟨(unit20 14, unit20 15), by simp [witness20FidPart, revPair20]⟩
    · exact ⟨(unit20 15, unit20 16), by simp [witness20FidPart, revPair20]⟩
    · exact ⟨(unit20 16, unit20 17), by simp [witness20FidPart, revPair20]⟩
    · exact ⟨(unit20 17, unit20 18), by simp [witness20FidPart, revPair20]⟩
    · exact ⟨(unit20 18, unit20 19), by simp [witness20FidPart, revPair20]⟩
    · exact ⟨(0, unit20 12), by simp [witness20FidPart, acrPair20]⟩
  pairwise_disjoint := by
    intro i j hij
    have hp : ∀ s t, s ≠ t → Disjoint (acrPair20 s) (acrPair20 t) :=
      fun _ _ h ↦ acrPair20_disjoint h
    have hr : ∀ a b c d, (a, b) ≠ (c, d) → (a, b) ≠ (d, c) →
        Disjoint (revPair20 a b) (revPair20 c d) := fun _ _ _ _ h1 h2 ↦ revPair20_disjoint h1 h2
    have har : ∀ s a b, Disjoint (acrPair20 s) (revPair20 a b) := acrPair20_disjoint_revPair20
    have h1 : ∀ {k : Fin 10}, k ≠ 0 → k ≠ 1 →
        Disjoint (witness20FidPart 1) (witness20FidPart k) := by
      intro k hk0 hk1
      fin_cases k
      · exact absurd rfl hk0
      · exact absurd rfl hk1
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact hp _ _ (by decide)
    have h9 : ∀ {k : Fin 10}, k ≠ 0 → k ≠ 9 →
        Disjoint (witness20FidPart 9) (witness20FidPart k) := by
      intro k hk0 hk9
      fin_cases k
      · exact absurd rfl hk0
      · exact hp _ _ (by decide)
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact har _ _ _
      · exact absurd rfl hk9
    have hrev : ∀ {a b : Fin 10}, a ≠ 0 → a ≠ 1 → a ≠ 9 → b ≠ 0 → b ≠ 1 → b ≠ 9 → a ≠ b →
        Disjoint (witness20FidPart a) (witness20FidPart b) := by
      intro a b ha0 ha1 ha9 hb0 hb1 hb9 hab
      fin_cases a
      · exact absurd rfl ha0
      · exact absurd rfl ha1
      all_goals
        first
        | exact absurd rfl ha9
        | (fin_cases b
           · exact absurd rfl hb0
           · exact absurd rfl hb1
           all_goals
             first
             | exact absurd rfl hb9
             | exact absurd rfl hab
             | exact hr _ _ _ _ (by decide) (by decide))
    by_cases hi0 : i = 0
    · subst hi0; exact witness20FidPart_zero_disjoint hij.symm
    · by_cases hj0 : j = 0
      · subst hj0; exact (witness20FidPart_zero_disjoint hi0).symm
      · by_cases hi1 : i = 1
        · subst hi1; exact h1 hj0 hij.symm
        · by_cases hj1 : j = 1
          · subst hj1; exact (h1 hi0 hij).symm
          · by_cases hi9 : i = 9
            · subst hi9; exact h9 hj0 hij.symm
            · by_cases hj9 : j = 9
              · subst hj9; exact (h9 hi0 hij).symm
              · exact hrev hi0 hi1 hi9 hj0 hj1 hj9 hij
  mem_iff := by
    intro r
    change r ∈ witness20ABPart false ∪ witness20ABPart true ↔ ∃ i, r ∈ witness20FidPart i
    simp only [witness20ABPart, Finset.mem_union]
    constructor
    · rintro (((h0 | h1) | h9) | ((((((h2 | h3) | h4) | h5) | h6) | h7) | h8))
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨9, h9⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨4, h4⟩
      · exact ⟨5, h5⟩
      · exact ⟨6, h6⟩
      · exact ⟨7, h7⟩
      · exact ⟨8, h8⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp only [witness20FidPart, Finset.mem_union] at hi ⊢ <;> tauto

/-- The binary coarsening `D_AB` (`N_A` = `false`, `N_B` = `true`) of `sharpnessWitness20`. -/
def sharpnessWitness20AB : sharpnessWitness20.ReactionDecomposition Bool where
  part := witness20ABPart
  subset := by
    intro b r hr
    change r ∈ witness20ABPart false ∪ witness20ABPart true
    cases b <;> simp only [Finset.mem_union] <;> tauto
  nonempty := by
    intro b
    cases b
    · exact ⟨(0, unit20 0), by simp [witness20ABPart, witness20FidPart, acrPair20]⟩
    · exact ⟨(unit20 10, unit20 13), by simp [witness20ABPart, witness20FidPart, revPair20]⟩
  pairwise_disjoint := by
    intro a b hab
    have hdisj : Disjoint (witness20ABPart false) (witness20ABPart true) := by
      simp only [witness20ABPart]
      repeat' rw [Finset.disjoint_union_left]
      repeat' rw [Finset.disjoint_union_right]
      repeat' constructor
      all_goals first
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 2)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 3)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 4)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 5)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 6)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 7)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 8)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 2)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 3)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 4)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 5)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 6)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 7)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 8)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (9 : Fin 10) ≠ 2)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (9 : Fin 10) ≠ 3)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (9 : Fin 10) ≠ 4)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (9 : Fin 10) ≠ 5)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (9 : Fin 10) ≠ 6)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (9 : Fin 10) ≠ 7)
        | exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (9 : Fin 10) ≠ 8)
    cases a <;> cases b
    · exact absurd rfl hab
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hab
  mem_iff := by
    intro r
    change r ∈ witness20ABPart false ∪ witness20ABPart true ↔ ∃ b, r ∈ witness20ABPart b
    simp only [Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun h' ↦ ⟨false, h'⟩) (fun h' ↦ ⟨true, h'⟩),
      fun ⟨b, hb⟩ ↦ by cases b <;> [exact Or.inl hb; exact Or.inr hb]⟩

private lemma sum_witness20Reactions (f : (Fin 20 → ℕ) × (Fin 20 → ℕ) → ℝ) :
    (∑ r ∈ witness20Reactions, f r) =
      (∑ r ∈ acrPair20 0, f r) + (∑ r ∈ acrPair20 1, f r) + (∑ r ∈ acrPair20 2, f r) +
      (∑ r ∈ acrPair20 3, f r) + (∑ r ∈ acrPair20 4, f r) + (∑ r ∈ acrPair20 5, f r) +
      (∑ r ∈ acrPair20 11, f r) + (∑ r ∈ acrPair20 12, f r) +
      (∑ r ∈ revPair20 6 7, f r) + (∑ r ∈ revPair20 7 8, f r) +
      (∑ r ∈ revPair20 8 9, f r) + (∑ r ∈ revPair20 9 10, f r) +
      (∑ r ∈ revPair20 10 13, f r) + (∑ r ∈ revPair20 13 14, f r) +
      (∑ r ∈ revPair20 14 15, f r) + (∑ r ∈ revPair20 15 16, f r) +
      (∑ r ∈ revPair20 16 17, f r) + (∑ r ∈ revPair20 17 18, f r) +
      (∑ r ∈ revPair20 18 19, f r) := by
  have hAB : (∑ r ∈ witness20Reactions, f r) =
      (∑ r ∈ witness20ABPart false, f r) + (∑ r ∈ witness20ABPart true, f r) :=
    Finset.sum_union (sharpnessWitness20AB.pairwise_disjoint (by decide : false ≠ true))
  have hA : (∑ r ∈ witness20ABPart false, f r) =
      ((∑ r ∈ witness20FidPart 0, f r) + (∑ r ∈ witness20FidPart 1, f r)) +
        (∑ r ∈ witness20FidPart 9, f r) := by
    simp only [witness20ABPart]
    rw [Finset.sum_union, Finset.sum_union]
    · exact sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 1)
    · rw [Finset.disjoint_union_left]
      exact ⟨sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 9),
        sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 9)⟩
  have hB : (∑ r ∈ witness20ABPart true, f r) =
      ((((((∑ r ∈ witness20FidPart 2, f r) + (∑ r ∈ witness20FidPart 3, f r)) +
        (∑ r ∈ witness20FidPart 4, f r)) + (∑ r ∈ witness20FidPart 5, f r)) +
        (∑ r ∈ witness20FidPart 6, f r)) + (∑ r ∈ witness20FidPart 7, f r)) +
        (∑ r ∈ witness20FidPart 8, f r) := by
    simp only [witness20ABPart]
    repeat' rw [Finset.sum_union (by
      repeat' rw [Finset.disjoint_union_left]
      repeat' constructor
      all_goals exact sharpnessWitness20Fid.pairwise_disjoint (by decide))]
  have h0 : (∑ r ∈ witness20FidPart 0, f r) =
      (((((((((∑ r ∈ acrPair20 0, f r) + (∑ r ∈ acrPair20 1, f r)) +
        (∑ r ∈ acrPair20 2, f r)) + (∑ r ∈ acrPair20 3, f r)) +
        (∑ r ∈ acrPair20 4, f r)) + (∑ r ∈ acrPair20 5, f r)) +
        (∑ r ∈ revPair20 6 7, f r)) + (∑ r ∈ revPair20 7 8, f r)) +
        (∑ r ∈ revPair20 8 9, f r)) + (∑ r ∈ revPair20 9 10, f r) := by
    simp only [witness20FidPart]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union,
      Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · exact acrPair20_disjoint (by decide)
    · simp only [Finset.disjoint_union_left]
      exact ⟨acrPair20_disjoint (by decide), acrPair20_disjoint (by decide)⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨acrPair20_disjoint (by decide), acrPair20_disjoint (by decide)⟩,
        acrPair20_disjoint (by decide)⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨acrPair20_disjoint (by decide), acrPair20_disjoint (by decide)⟩,
        acrPair20_disjoint (by decide)⟩, acrPair20_disjoint (by decide)⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨acrPair20_disjoint (by decide), acrPair20_disjoint (by decide)⟩,
        acrPair20_disjoint (by decide)⟩, acrPair20_disjoint (by decide)⟩,
        acrPair20_disjoint (by decide)⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨⟨acrPair20_disjoint_revPair20 _ _ _, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨⟨⟨acrPair20_disjoint_revPair20 _ _ _, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩,
        revPair20_disjoint (by decide) (by decide)⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨⟨⟨⟨acrPair20_disjoint_revPair20 _ _ _, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩,
        revPair20_disjoint (by decide) (by decide)⟩,
        revPair20_disjoint (by decide) (by decide)⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨acrPair20_disjoint_revPair20 _ _ _, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩,
        acrPair20_disjoint_revPair20 _ _ _⟩, acrPair20_disjoint_revPair20 _ _ _⟩,
        revPair20_disjoint (by decide) (by decide)⟩,
        revPair20_disjoint (by decide) (by decide)⟩,
        revPair20_disjoint (by decide) (by decide)⟩
  rw [hAB, hA, hB, h0]
  simp only [witness20FidPart]
  ring

private lemma witness20_posEquilibria_iff (x : Fin 20 → ℝ) :
    x ∈ sharpnessWitness20.posEquilibria sharpnessWitness20Kinetics.toPowerLawKinetics.rate ↔
      (∀ s : Fin 20, 0 < x s) ∧
      (∀ s ∈ ({0, 1, 2, 3, 4, 5, 11, 12} : Finset (Fin 20)), x s = 1) ∧
      (x 6 = x 7 ∧ x 7 = x 8 ∧ x 8 = x 9 ∧ x 9 = x 10 ∧
       x 10 = x 13 ∧ x 13 = x 14 ∧ x 14 = x 15 ∧ x 15 = x 16 ∧
       x 16 = x 17 ∧ x 17 = x 18 ∧ x 18 = x 19) := by
  rw [ReactionNetwork.mem_posEquilibria_iff]
  refine and_congr_right fun hx ↦ ?_
  have hrate : ∀ s : Fin 20,
      sharpnessWitness20.speciesRate sharpnessWitness20Kinetics.toPowerLawKinetics.rate x s =
        match s.1 with
        | 0 => 1 - (x 0) ^ 2
        | 1 => 1 - (x 1) ^ 2
        | 2 => 1 - (x 2) ^ 2
        | 3 => 1 - (x 3) ^ 2
        | 4 => 1 - (x 4) ^ 2
        | 5 => 1 - (x 5) ^ 2
        | 6 => x 7 - x 6
        | 7 => x 6 + x 8 - 2 * x 7
        | 8 => x 7 + x 9 - 2 * x 8
        | 9 => x 8 + x 10 - 2 * x 9
        | 10 => x 9 + x 13 - 2 * x 10
        | 11 => 1 - (x 11) ^ 2
        | 12 => 1 - (x 12) ^ 2
        | 13 => x 10 + x 14 - 2 * x 13
        | 14 => x 13 + x 15 - 2 * x 14
        | 15 => x 14 + x 16 - 2 * x 15
        | 16 => x 15 + x 17 - 2 * x 16
        | 17 => x 16 + x 18 - 2 * x 17
        | 18 => x 17 + x 19 - 2 * x 18
        | 19 => x 18 - x 19
        | _ => 0 := by
    intro s
    rw [ReactionNetwork.speciesRate_apply]
    have hrate1 : ∀ r : ↥sharpnessWitness20.reactions,
        sharpnessWitness20Kinetics.toPowerLawKinetics.rate x r = ∏ j : Fin 20, x j ^ r.1.1 j := by
      intro r
      rw [MassActionKinetics.rate_eq_prod_pow]
      change (1 : ℝ) * _ = _
      rw [one_mul]
    simp_rw [hrate1]
    change (∑ r ∈ witness20Reactions.attach,
      (∏ j : Fin 20, x j ^ r.1.1 j) * ReactionNetwork.reactionVector r.1 s) = _
    rw [Finset.sum_attach witness20Reactions
      (fun r ↦ (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s)]
    have hacr_sum : ∀ k : Fin 20,
        (∑ r ∈ acrPair20 k, (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s) =
          if s = k then 1 - (x k) ^ 2 else 0 := by
      intro k
      have hne : ((0 : Fin 20 → ℕ), unit20 k) ≠ (two20 k, unit20 k) :=
        fun h ↦ two20_ne_zero k (congrArg Prod.fst h).symm
      rw [acrPair20, Finset.sum_pair hne]
      simp only [ReactionNetwork.reactionVector_apply, Pi.zero_apply, pow_zero,
        Finset.prod_const_one, one_mul, unit20, two20]
      split_ifs with hsk
      · subst hsk
        have hprod : (∏ j : Fin 20, x j ^ (if j = s then 2 else 0)) = (x s) ^ 2 := by
          rw [Finset.prod_eq_single s (fun j _ hj ↦ by simp [hj])
            (fun h ↦ absurd (Finset.mem_univ s) h)]
          simp
        rw [hprod]
        norm_num
        ring
      · have hprod : (∏ j : Fin 20, x j ^ (if j = k then 2 else 0)) = (x k) ^ 2 := by
          rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
          simp
        rw [hprod]
        norm_num
    have hrev_sum : ∀ {a b : Fin 20}, a ≠ b →
        (∑ r ∈ revPair20 a b, (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s) =
          (if s = b then x a - x b else 0) + (if s = a then x b - x a else 0) := by
      intro a b hab
      have hne : (unit20 a, unit20 b) ≠ (unit20 b, unit20 a) :=
        fun h ↦ hab (unit20_injective (congrArg Prod.fst h))
      rw [revPair20, Finset.sum_pair hne]
      have hpa : (∏ j : Fin 20, x j ^ unit20 a j) = x a := by
        rw [Finset.prod_eq_single a (fun j _ hj ↦ by simp [unit20, hj])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        simp [unit20]
      have hpb : (∏ j : Fin 20, x j ^ unit20 b j) = x b := by
        rw [Finset.prod_eq_single b (fun j _ hj ↦ by simp [unit20, hj])
          (fun h ↦ absurd (Finset.mem_univ b) h)]
        simp [unit20]
      rw [hpa, hpb]
      simp only [ReactionNetwork.reactionVector_apply, unit20]
      split_ifs <;> subst_vars <;> norm_num <;> ring
    rw [sum_witness20Reactions]
    simp only [hacr_sum, hrev_sum (by decide : (6 : Fin 20) ≠ 7),
      hrev_sum (by decide : (7 : Fin 20) ≠ 8), hrev_sum (by decide : (8 : Fin 20) ≠ 9),
      hrev_sum (by decide : (9 : Fin 20) ≠ 10), hrev_sum (by decide : (10 : Fin 20) ≠ 13),
      hrev_sum (by decide : (13 : Fin 20) ≠ 14), hrev_sum (by decide : (14 : Fin 20) ≠ 15),
      hrev_sum (by decide : (15 : Fin 20) ≠ 16), hrev_sum (by decide : (16 : Fin 20) ≠ 17),
      hrev_sum (by decide : (17 : Fin 20) ≠ 18), hrev_sum (by decide : (18 : Fin 20) ≠ 19)]
    fin_cases s <;> norm_num <;> ring
  have hsq1 : ∀ y : ℝ, 0 < y → (1 - y ^ 2 = 0 ↔ y = 1) := by
    intro y hy
    constructor
    · intro h
      have hsq : y ^ 2 = 1 := by linarith
      have hfac : (y - 1) * (y + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · intro h; rw [h]; norm_num
  constructor
  · intro h0
    have hs : ∀ s : Fin 20, sharpnessWitness20.speciesRate
        sharpnessWitness20Kinetics.toPowerLawKinetics.rate x s = 0 := fun s ↦ congrFun h0 s
    refine ⟨?_, ?_⟩
    · intro s hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hsq1 _ (hx 0)).mp (by have h := hrate 0; rw [hs 0] at h; exact h.symm)
      · exact (hsq1 _ (hx 1)).mp (by have h := hrate 1; rw [hs 1] at h; exact h.symm)
      · exact (hsq1 _ (hx 2)).mp (by have h := hrate 2; rw [hs 2] at h; exact h.symm)
      · exact (hsq1 _ (hx 3)).mp (by have h := hrate 3; rw [hs 3] at h; exact h.symm)
      · exact (hsq1 _ (hx 4)).mp (by have h := hrate 4; rw [hs 4] at h; exact h.symm)
      · exact (hsq1 _ (hx 5)).mp (by have h := hrate 5; rw [hs 5] at h; exact h.symm)
      · exact (hsq1 _ (hx 11)).mp (by have h := hrate 11; rw [hs 11] at h; exact h.symm)
      · exact (hsq1 _ (hx 12)).mp (by have h := hrate 12; rw [hs 12] at h; exact h.symm)
    · have h6 : x 7 - x 6 = 0 := by have h := hrate 6; rw [hs 6] at h; exact h.symm
      have h7 : x 6 + x 8 - 2 * x 7 = 0 := by have h := hrate 7; rw [hs 7] at h; exact h.symm
      have h8 : x 7 + x 9 - 2 * x 8 = 0 := by have h := hrate 8; rw [hs 8] at h; exact h.symm
      have h9 : x 8 + x 10 - 2 * x 9 = 0 := by have h := hrate 9; rw [hs 9] at h; exact h.symm
      have h10 : x 9 + x 13 - 2 * x 10 = 0 := by have h := hrate 10; rw [hs 10] at h; exact h.symm
      have h13 : x 10 + x 14 - 2 * x 13 = 0 := by have h := hrate 13; rw [hs 13] at h; exact h.symm
      have h14 : x 13 + x 15 - 2 * x 14 = 0 := by have h := hrate 14; rw [hs 14] at h; exact h.symm
      have h15 : x 14 + x 16 - 2 * x 15 = 0 := by have h := hrate 15; rw [hs 15] at h; exact h.symm
      have h16 : x 15 + x 17 - 2 * x 16 = 0 := by have h := hrate 16; rw [hs 16] at h; exact h.symm
      have h17 : x 16 + x 18 - 2 * x 17 = 0 := by have h := hrate 17; rw [hs 17] at h; exact h.symm
      have h18 : x 17 + x 19 - 2 * x 18 = 0 := by have h := hrate 18; rw [hs 18] at h; exact h.symm
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hacr, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
    ext s
    rw [hrate s]
    fin_cases s <;>
      first
      | exact (hsq1 _ (hx _)).mpr (hacr _ (by decide))
      | (norm_num; linarith)

/-- The 20-species mass-action witness has nonempty positive equilibria (`x ≡ 1`) and
`m_ACR = 8` (`{0, 1, 2, 3, 4, 5, 11, 12}`). -/
theorem sharpnessWitness20_nonempty_and_numACR :
    (sharpnessWitness20.posEquilibria
      sharpnessWitness20Kinetics.toPowerLawKinetics.rate).Nonempty ∧
    sharpnessWitness20.numACRSpecies
      sharpnessWitness20Kinetics.toPowerLawKinetics.rate = 8 := by
  have h1_mem : (fun _ : Fin 20 ↦ (1 : ℝ)) ∈
      sharpnessWitness20.posEquilibria sharpnessWitness20Kinetics.toPowerLawKinetics.rate := by
    rw [witness20_posEquilibria_iff]
    exact ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ rfl, by norm_num⟩
  have h2_mem : (fun s : Fin 20 ↦ if s ∈ ({0, 1, 2, 3, 4, 5, 11, 12} : Finset (Fin 20))
      then (1 : ℝ) else 2) ∈
      sharpnessWitness20.posEquilibria sharpnessWitness20Kinetics.toPowerLawKinetics.rate := by
    rw [witness20_posEquilibria_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro s; split_ifs <;> norm_num
    · intro s hs; simp [hs]
    · norm_num
  refine ⟨⟨_, h1_mem⟩, ?_⟩
  classical
  rw [ReactionNetwork.numACRSpecies_def]
  have hfilt : (Finset.univ.filter fun X : Fin 20 ↦
      sharpnessWitness20.HasACR sharpnessWitness20Kinetics.toPowerLawKinetics.rate X) =
      ({0, 1, 2, 3, 4, 5, 11, 12} : Finset (Fin 20)) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hX
      by_contra hnot
      have heq := hX.2 _ h1_mem _ h2_mem
      simp [hnot] at heq
    · intro hX
      refine ⟨⟨_, h1_mem⟩, fun x hx y hy ↦ ?_⟩
      rw [(witness20_posEquilibria_iff x).mp hx |>.2.1 X hX,
        (witness20_posEquilibria_iff y).mp hy |>.2.1 X hX]
  rw [hfilt]
  decide

end ConcreteWitness20

end Papers.arxiv_2304_03611
