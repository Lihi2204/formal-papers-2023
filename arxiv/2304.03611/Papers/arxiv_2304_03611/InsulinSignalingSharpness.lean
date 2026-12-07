module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo R. Mendoza, Dylan Antonio SJ.
   Talabis, Editha C. Jose, Lauro L. Fontanil, "Absolute Concentration Robustness in Rank-One
   Kinetic Systems", arXiv:2304.03611v1, https://arxiv.org/abs/2304.03611v1. Original paper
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
# Sharpness of Independent Subnetwork Variation Bounds (Section 5.3.3)

Formalization of **Section 5.3.3** (*The example of metabolic insulin signaling in healthy cells*)
from Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, and Lauro L.
Fontanil, *Absolute Concentration Robustness in Rank-One Kinetic Systems* (`arXiv:2304.03611v1`):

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
2. **`sharpnessWitness20`, `sharpnessWitness20_nonempty_and_numACR`, &
   `sharpnessWitness20_satisfies_insulin_sharpness`**:
   Explicit 20-species mass-action kinetic realization with independent 10-component decomposition
   and independent `N_A ∪ N_B` coarsening proving that all hypotheses of
   `insulin_fid_and_coarsening_sharpness` are jointly inhabited and satisfied.
-/

public section

open Finset Function Dynamics

namespace Papers.arxiv_2304_03611

section SharpnessTheorem

/-- **Section 5.3.3 (Sharpness of Propositions 5.3.2 and 5.3.3)**:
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
    have h0 : N_i_non.numACRSpecies (K_fid i) = 0 := by simpa using hacr_fid_zero i hi
    have hv_non : equilibriaVariation N_i_non (K_fid i) = 1 := by
      rw [equilibriaVariation_def, h0]
      have hm_pos : (0 : ℝ) < N_i_non.numSpecies := by exact_mod_cast N_i_non.numSpecies_pos
      rw [Nat.cast_zero, sub_zero, div_self hm_pos.ne']
    have hv_emb : equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) = 1 := by
      rw [equilibriaVariation_def, hacr_eq, h0, show N_i.numSpecies = 20 by simp [N_i]]; norm_num
    exact ⟨by rw [hvN, hv_non]; norm_num, hv_non, hv_emb⟩
  · intro i hi N_i N_i_non instF
    have hacr_eq : N_i.numACRSpecies (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) =
        N_i_non.numACRSpecies (K_fid i) :=
      (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N (D_fid.part i) (D_fid.subset i)
        (D_fid.nonempty i) _ (K_fid i) (hdep_fid i) (hmatch_fid i)).2
    have h1 : N_i_non.numACRSpecies (K_fid i) = 1 := by simpa using hacr_fid_one i hi
    have hm1 : N_i_non.numSpecies = 1 := by
      rw [ReactionNetwork.numSpecies_def, ← Nat.card_eq_fintype_card]; exact hcard_fid_one i hi
    have hv_non : equilibriaVariation N_i_non (K_fid i) = 0 := by
      rw [equilibriaVariation_def, hm1, h1]; norm_num
    have hv_emb : equilibriaVariation N_i (fun x r ↦ K x ⟨r.1, D_fid.subset i r.2⟩) = 19 / 20 := by
      rw [equilibriaVariation_def, hacr_eq, h1, show N_i.numSpecies = 20 by simp [N_i]]; norm_num
    refine ⟨hv_non, by rw [hvN]; norm_num, by rw [hvN, hv_emb]; norm_num, hv_emb,
      by rw [hv_emb, hv_non, hm20, hm1]; norm_num⟩
  · intro N_A N_A_non instF
    have hacr_eq : N_A.numACRSpecies (fun x r ↦ K x ⟨r.1, D_AB.subset false r.2⟩) =
        N_A_non.numACRSpecies (K_AB false) :=
      (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N (D_AB.part false) (D_AB.subset false)
        (D_AB.nonempty false) _ (K_AB false) (hdep_AB false) (hmatch_AB false)).2
    have h8 : N_A_non.numACRSpecies (K_AB false) = 8 := by simpa using hacr_A
    have hm13 : N_A_non.numSpecies = 13 := by
      rw [ReactionNetwork.numSpecies_def, ← Nat.card_eq_fintype_card]; exact hcard_A
    have hv_non : equilibriaVariation N_A_non (K_AB false) = 5 / 13 := by
      rw [equilibriaVariation_def, hm13, h8]; norm_num
    have hv_emb : equilibriaVariation N_A (fun x r ↦ K x ⟨r.1, D_AB.subset false r.2⟩) =
        equilibriaVariation N K := by
      rw [hvN, equilibriaVariation_def, hacr_eq, h8,
        show N_A.numSpecies = 20 by simp [N_A]]; norm_num
    exact ⟨hv_non, by rw [hv_non, hvN]; norm_num, hv_emb⟩
  · intro N_B N_B_non instF
    have hacr_eq : N_B.numACRSpecies (fun x r ↦ K x ⟨r.1, D_AB.subset true r.2⟩) =
        N_B_non.numACRSpecies (K_AB true) :=
      (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded N (D_AB.part true) (D_AB.subset true)
        (D_AB.nonempty true) _ (K_AB true) (hdep_AB true) (hmatch_AB true)).2
    have h0 : N_B_non.numACRSpecies (K_AB true) = 0 := by simpa using hacr_B
    have hv_non : equilibriaVariation N_B_non (K_AB true) = 1 := by
      rw [equilibriaVariation_def, h0]
      have hm_pos : (0 : ℝ) < N_B_non.numSpecies := by exact_mod_cast N_B_non.numSpecies_pos
      rw [Nat.cast_zero, sub_zero, div_self hm_pos.ne']
    have hv_emb : equilibriaVariation N_B (fun x r ↦ K x ⟨r.1, D_AB.subset true r.2⟩) = 1 := by
      rw [equilibriaVariation_def, hacr_eq, h0, show N_B.numSpecies = 20 by simp [N_B]]; norm_num
    exact ⟨by rw [hvN, hv_non]; norm_num, hv_non, hv_emb⟩

end SharpnessTheorem

section ConcreteWitness20

/-- Unit complex vector `e_s : Fin 20 → ℕ`. -/
@[expose] def unit20 (s : Fin 20) : Fin 20 → ℕ := fun j ↦ if j = s then 1 else 0

/-- Two-species complex `2 e_s : Fin 20 → ℕ`. -/
@[expose] def two20 (s : Fin 20) : Fin 20 → ℕ := fun j ↦ if j = s then 2 else 0

/-- Two-reaction ACR pair `{0 → e_s, 2 e_s → e_s}` on species `s : Fin 20`. -/
@[expose] def acrPair20 (s : Fin 20) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  {(0, unit20 s), (two20 s, unit20 s)}

/-- Two-reaction reversible exchange pair `{e_a → e_b, e_b → e_a}` on species `a, b : Fin 20`. -/
@[expose] def revPair20 (a b : Fin 20) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  {(unit20 a, unit20 b), (unit20 b, unit20 a)}

/-- Reaction set for the `i`-th FID component (`i : Fin 10`) of the 20-species witness:
- `i = 0` (`N₁`): ACR pairs on `{0..5}` and reversible chain on `{6..10}` (11 active species);
- `i = 1` (`N₂`): ACR pair on `{11}` (1 active species);
- `i = 2..8` (`N₃..N₉`): reversible chain `10 ⇄ 13 ⇄ 14 ⇄ 15 ⇄ 16 ⇄ 17 ⇄ 18 ⇄ 19`;
- `i = 9` (`N₁₀`): ACR pair on `{12}` (1 active species). -/
@[expose] def witness20FidPart (i : Fin 10) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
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
@[expose] def witness20ABPart (b : Bool) : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  match b with
  | false => witness20FidPart 0 ∪ witness20FidPart 1 ∪ witness20FidPart 9
  | true =>
    witness20FidPart 2 ∪ witness20FidPart 3 ∪ witness20FidPart 4 ∪ witness20FidPart 5 ∪
      witness20FidPart 6 ∪ witness20FidPart 7 ∪ witness20FidPart 8

/-- Full reaction set of the 20-species sharpness witness. -/
@[expose] def witness20Reactions : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)) :=
  witness20ABPart false ∪ witness20ABPart true

private lemma unit20_ne_zero (s : Fin 20) : unit20 s ≠ 0 :=
  fun h ↦ by have := congrFun h s; simp [unit20] at this

private lemma two20_ne_zero (s : Fin 20) : two20 s ≠ 0 :=
  fun h ↦ by have := congrFun h s; simp [two20] at this

private lemma unit20_ne_two20 (s t : Fin 20) : unit20 s ≠ two20 t := fun h ↦ by
  have := congrFun h s; simp only [unit20, two20, ite_true] at this; split_ifs at this; omega

private lemma unit20_injective : Function.Injective unit20 := fun a _ h ↦ by
  have := congrFun h a; simp only [unit20, ite_true] at this; split_ifs at this with hba; exact hba

private lemma two20_injective : Function.Injective two20 := fun a _ h ↦ by
  have := congrFun h a; simp only [two20, ite_true] at this; split_ifs at this with hba; exact hba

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
@[expose] def acrSpecies20 : Finset (Fin 20) := {0, 1, 2, 3, 4, 5, 11, 12}

private lemma acrPair20_subset_witness20AB_false {s : Fin 20} (hs : s ∈ acrSpecies20) :
    acrPair20 s ⊆ witness20ABPart false := by
  simp only [acrSpecies20, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ hp ↦ by simp only [witness20ABPart, witness20FidPart, Finset.mem_union]; tauto

private lemma mem_witness20Reactions_cases {r : (Fin 20 → ℕ) × (Fin 20 → ℕ)}
    (hr : r ∈ witness20Reactions) :
    (∃ s ∈ acrSpecies20, r ∈ acrPair20 s) ∨ (∃ a b, a ≠ b ∧ r ∈ revPair20 a b) := by
  simp only [witness20Reactions, witness20ABPart, witness20FidPart, Finset.mem_union] at hr
  rcases hr with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
      ((((((h | h) | h) | h) | h) | h) | h)
  exacts [Or.inl ⟨0, by decide, h⟩, Or.inl ⟨1, by decide, h⟩, Or.inl ⟨2, by decide, h⟩,
    Or.inl ⟨3, by decide, h⟩, Or.inl ⟨4, by decide, h⟩, Or.inl ⟨5, by decide, h⟩,
    Or.inr ⟨6, 7, by decide, h⟩, Or.inr ⟨7, 8, by decide, h⟩, Or.inr ⟨8, 9, by decide, h⟩,
    Or.inr ⟨9, 10, by decide, h⟩, Or.inl ⟨11, by decide, h⟩, Or.inl ⟨12, by decide, h⟩,
    Or.inr ⟨10, 13, by decide, h⟩, Or.inr ⟨13, 14, by decide, h⟩, Or.inr ⟨14, 15, by decide, h⟩,
    Or.inr ⟨15, 16, by decide, h⟩, Or.inr ⟨16, 17, by decide, h⟩, Or.inr ⟨17, 18, by decide, h⟩,
    Or.inr ⟨18, 19, by decide, h⟩]

private lemma unit20_nonisolated (s : Fin 20) :
    ∃ z, (unit20 s, z) ∈ witness20Reactions ∨ (z, unit20 s) ∈ witness20Reactions := by
  by_cases hs : s ∈ acrSpecies20
  · exact ⟨0, Or.inr (Finset.mem_union_left _
      (acrPair20_subset_witness20AB_false hs (by simp [acrPair20])))⟩
  · let nbr : Fin 20 → Fin 20 := fun i ↦ match i.1 with
      | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 10 | 10 => 13 | 13 => 14
      | 14 => 15 | 15 => 16 | 16 => 17 | 17 => 18 | 18 => 19 | _ => 18
    refine ⟨unit20 (nbr s), Or.inl ?_⟩
    fin_cases s <;> try (refine absurd ?_ hs; decide)
    all_goals simp only [nbr, witness20Reactions, witness20ABPart, witness20FidPart,
      Finset.mem_union, revPair20, mem_insert, mem_singleton]; tauto

private lemma two20_nonisolated {s : Fin 20} (hs : s ∈ acrSpecies20) :
    ∃ z, (two20 s, z) ∈ witness20Reactions ∨ (z, two20 s) ∈ witness20Reactions :=
  ⟨unit20 s, Or.inl (Finset.mem_union_left _
    (acrPair20_subset_witness20AB_false hs (by simp [acrPair20])))⟩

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
    rcases hrs with rfl | rfl; exacts [⟨h0, hu s⟩, ⟨ht s hs, hu s⟩]
  · simp only [revPair20, mem_insert, mem_singleton] at hab
    rcases hab with rfl | rfl; exacts [⟨hu a, hu b⟩, ⟨hu b, hu a⟩]

/-- Concrete 20-species mass-action network witnessing Section 5.3.3 (`m = 20`, `rank = 19`). -/
@[expose] def sharpnessWitness20 : ReactionNetwork (Fin 20) where
  complexes := insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20)
  reactions := witness20Reactions
  complexes_nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  reactions_subset := by intro _ hr; exact witness20Reactions_subset hr
  loopless := by
    intro y _ hy
    rcases mem_witness20Reactions_cases hy with ⟨s, _, hs⟩ | ⟨a, b, hab, hrev⟩
    · simp only [acrPair20, mem_insert, mem_singleton, Prod.ext_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [unit20_ne_zero s (h2.symm.trans h1), unit20_ne_two20 s s (h2.symm.trans h1)]
    · simp only [revPair20, mem_insert, mem_singleton, Prod.ext_iff] at hrev
      rcases hrev with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [hab (unit20_injective (h1.symm.trans h2)), hab (unit20_injective (h2.symm.trans h1))]
  no_isolated := by
    intro y hy
    have hu : ∀ s, unit20 s ∈ insert 0 (Finset.univ.image unit20 ∪ acrSpecies20.image two20) :=
      fun s ↦ Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩))
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hy
    rcases hy with rfl | ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
    · exact ⟨unit20 0, hu 0, Or.inl (by
        simp [witness20Reactions, witness20ABPart, witness20FidPart, acrPair20])⟩
    · obtain ⟨z, h | h⟩ := unit20_nonisolated s
      exacts [⟨z, (witness20Reactions_subset h).2, Or.inl h⟩,
        ⟨z, (witness20Reactions_subset h).1, Or.inr h⟩]
    · obtain ⟨z, h | h⟩ := two20_nonisolated hs
      exacts [⟨z, (witness20Reactions_subset h).2, Or.inl h⟩,
        ⟨z, (witness20Reactions_subset h).1, Or.inr h⟩]

/-- Unit-rate mass-action kinetics on `sharpnessWitness20`. -/
@[expose] def sharpnessWitness20Kinetics : MassActionKinetics sharpnessWitness20 where
  rateConst := fun _ ↦ 1
  rateConst_pos := fun _ ↦ one_pos

private lemma disjoint_witness20FidPart_zero_of {S : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))}
    (h0 : Disjoint (acrPair20 0) S) (h1 : Disjoint (acrPair20 1) S)
    (h2 : Disjoint (acrPair20 2) S) (h3 : Disjoint (acrPair20 3) S)
    (h4 : Disjoint (acrPair20 4) S) (h5 : Disjoint (acrPair20 5) S)
    (h6 : Disjoint (revPair20 6 7) S) (h7 : Disjoint (revPair20 7 8) S)
    (h8 : Disjoint (revPair20 8 9) S) (h9 : Disjoint (revPair20 9 10) S) :
    Disjoint (witness20FidPart 0) S := by
  simp only [witness20FidPart, Finset.disjoint_union_left]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

private lemma witness20FidPart_zero_disjoint {i : Fin 10} (hi : i ≠ 0) :
    Disjoint (witness20FidPart 0) (witness20FidPart i) := by
  fin_cases i
  · exact absurd rfl hi
  all_goals
    apply disjoint_witness20FidPart_zero_of
    all_goals simp only [witness20FidPart]
    all_goals try with_reducible exact acrPair20_disjoint_revPair20 _ _ _
    all_goals try with_reducible exact (acrPair20_disjoint_revPair20 _ _ _).symm
    all_goals try (with_reducible apply acrPair20_disjoint; decide)
    all_goals (with_reducible apply revPair20_disjoint <;> decide)

/-- The 10-component FID reaction decomposition `D_fid` of `sharpnessWitness20`. -/
@[expose] def sharpnessWitness20Fid : sharpnessWitness20.ReactionDecomposition (Fin 10) where
  part := witness20FidPart
  subset := by
    intro i r hr
    change r ∈ witness20ABPart false ∪ witness20ABPart true
    simp only [witness20ABPart, Finset.mem_union]
    fin_cases i <;> tauto
  nonempty := by
    intro i; fin_cases i
    exacts [⟨(0, unit20 0), by simp [witness20FidPart, acrPair20]⟩,
      ⟨(0, unit20 11), by simp [witness20FidPart, acrPair20]⟩,
      ⟨(unit20 10, unit20 13), by simp [witness20FidPart, revPair20]⟩,
      ⟨(unit20 13, unit20 14), by simp [witness20FidPart, revPair20]⟩,
      ⟨(unit20 14, unit20 15), by simp [witness20FidPart, revPair20]⟩,
      ⟨(unit20 15, unit20 16), by simp [witness20FidPart, revPair20]⟩,
      ⟨(unit20 16, unit20 17), by simp [witness20FidPart, revPair20]⟩,
      ⟨(unit20 17, unit20 18), by simp [witness20FidPart, revPair20]⟩,
      ⟨(unit20 18, unit20 19), by simp [witness20FidPart, revPair20]⟩,
      ⟨(0, unit20 12), by simp [witness20FidPart, acrPair20]⟩]
  pairwise_disjoint := by
    have hlt : ∀ {a b : Fin 10}, a < b → Disjoint (witness20FidPart a) (witness20FidPart b) := by
      intro a b hab
      by_cases ha0 : a = 0
      · subst ha0; exact witness20FidPart_zero_disjoint hab.ne'
      · fin_cases a
        · exact absurd rfl ha0
        all_goals fin_cases b
        all_goals try (exfalso; revert hab; decide)
        all_goals simp only [witness20FidPart]
        all_goals try with_reducible exact acrPair20_disjoint_revPair20 _ _ _
        all_goals try with_reducible exact (acrPair20_disjoint_revPair20 _ _ _).symm
        all_goals try (with_reducible apply acrPair20_disjoint; decide)
        all_goals (with_reducible apply revPair20_disjoint <;> decide)
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    exacts [hlt h, absurd rfl hij, (hlt h).symm]
  mem_iff := fun r ↦ by
    change r ∈ witness20ABPart false ∪ witness20ABPart true ↔ ∃ i, r ∈ witness20FidPart i
    simp only [witness20ABPart, Finset.mem_union]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ by
      fin_cases i <;> simp only [witness20FidPart, Finset.mem_union] at hi ⊢ <;> tauto⟩
    rintro (((h0 | h1) | h9) | ((((((h2 | h3) | h4) | h5) | h6) | h7) | h8))
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨9, h9⟩, ⟨2, h2⟩, ⟨3, h3⟩,
      ⟨4, h4⟩, ⟨5, h5⟩, ⟨6, h6⟩, ⟨7, h7⟩, ⟨8, h8⟩]

/-- The binary coarsening `D_AB` (`N_A` = `false`, `N_B` = `true`) of `sharpnessWitness20`. -/
@[expose] def sharpnessWitness20AB : sharpnessWitness20.ReactionDecomposition Bool where
  part := witness20ABPart
  subset := by
    intro b r hr
    change r ∈ witness20ABPart false ∪ witness20ABPart true
    cases b <;> simp only [Finset.mem_union] <;> tauto
  nonempty := by
    intro b; cases b
    · exact ⟨(0, unit20 0), by simp [witness20ABPart, witness20FidPart, acrPair20]⟩
    · exact ⟨(unit20 10, unit20 13), by simp [witness20ABPart, witness20FidPart, revPair20]⟩
  pairwise_disjoint := by
    have hdisj : Disjoint (witness20ABPart false) (witness20ABPart true) := by
      simp only [witness20ABPart]
      repeat' rw [Finset.disjoint_union_left]
      repeat' rw [Finset.disjoint_union_right]
      repeat' constructor
      all_goals exact sharpnessWitness20Fid.pairwise_disjoint (by decide)
    intro a b hab
    cases a <;> cases b <;> (first | exact absurd rfl hab | exact hdisj | exact hdisj.symm)
  mem_iff := by
    intro r
    change r ∈ witness20ABPart false ∪ witness20ABPart true ↔ ∃ b, r ∈ witness20ABPart b
    simp only [Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun h' ↦ ⟨false, h'⟩) (fun h' ↦ ⟨true, h'⟩),
      fun ⟨b, hb⟩ ↦ by cases b <;> [exact Or.inl hb; exact Or.inr hb]⟩

private lemma sum_witness20ABPart_false (f : (Fin 20 → ℕ) × (Fin 20 → ℕ) → ℝ) :
    (∑ r ∈ witness20ABPart false, f r) = (∑ r ∈ acrPair20 0, f r) + (∑ r ∈ acrPair20 1, f r) +
      (∑ r ∈ acrPair20 2, f r) + (∑ r ∈ acrPair20 3, f r) + (∑ r ∈ acrPair20 4, f r) +
      (∑ r ∈ acrPair20 5, f r) + (∑ r ∈ acrPair20 11, f r) + (∑ r ∈ acrPair20 12, f r) +
      (∑ r ∈ revPair20 6 7, f r) + (∑ r ∈ revPair20 7 8, f r) +
      (∑ r ∈ revPair20 8 9, f r) + (∑ r ∈ revPair20 9 10, f r) := by
  have hAB : (∑ r ∈ witness20ABPart false, f r) =
      ((∑ r ∈ witness20FidPart 0, f r) + (∑ r ∈ witness20FidPart 1, f r)) +
        (∑ r ∈ witness20FidPart 9, f r) := by
    simp only [witness20ABPart]
    rw [Finset.sum_union (show Disjoint (witness20FidPart 0 ∪ witness20FidPart 1)
          (witness20FidPart 9) from Finset.disjoint_union_left.mpr
        ⟨sharpnessWitness20Fid.pairwise_disjoint (by decide : (0 : Fin 10) ≠ 9),
         sharpnessWitness20Fid.pairwise_disjoint (by decide : (1 : Fin 10) ≠ 9)⟩),
      Finset.sum_union (show Disjoint (witness20FidPart 0) (witness20FidPart 1) from
        sharpnessWitness20Fid.pairwise_disjoint (by decide))]
  have h0 : (∑ r ∈ witness20FidPart 0, f r) =
      (((((((((∑ r ∈ acrPair20 0, f r) + (∑ r ∈ acrPair20 1, f r)) + (∑ r ∈ acrPair20 2, f r)) +
        (∑ r ∈ acrPair20 3, f r)) + (∑ r ∈ acrPair20 4, f r)) + (∑ r ∈ acrPair20 5, f r)) +
        (∑ r ∈ revPair20 6 7, f r)) + (∑ r ∈ revPair20 7 8, f r)) +
        (∑ r ∈ revPair20 8 9, f r)) + (∑ r ∈ revPair20 9 10, f r) := by
    simp only [witness20FidPart]
    repeat' rw [Finset.sum_union (by
      repeat' rw [Finset.disjoint_union_left]
      repeat' constructor
      all_goals try with_reducible exact acrPair20_disjoint_revPair20 _ _ _
      all_goals try (with_reducible apply acrPair20_disjoint; decide)
      all_goals (with_reducible apply revPair20_disjoint <;> decide))]
  rw [hAB, h0]; simp only [witness20FidPart]; ring

private lemma sum_witness20Reactions (f : (Fin 20 → ℕ) × (Fin 20 → ℕ) → ℝ) :
    (∑ r ∈ witness20Reactions, f r) = (∑ r ∈ acrPair20 0, f r) + (∑ r ∈ acrPair20 1, f r) +
      (∑ r ∈ acrPair20 2, f r) + (∑ r ∈ acrPair20 3, f r) + (∑ r ∈ acrPair20 4, f r) +
      (∑ r ∈ acrPair20 5, f r) + (∑ r ∈ acrPair20 11, f r) + (∑ r ∈ acrPair20 12, f r) +
      (∑ r ∈ revPair20 6 7, f r) + (∑ r ∈ revPair20 7 8, f r) + (∑ r ∈ revPair20 8 9, f r) +
      (∑ r ∈ revPair20 9 10, f r) + (∑ r ∈ revPair20 10 13, f r) +
      (∑ r ∈ revPair20 13 14, f r) + (∑ r ∈ revPair20 14 15, f r) +
      (∑ r ∈ revPair20 15 16, f r) + (∑ r ∈ revPair20 16 17, f r) +
      (∑ r ∈ revPair20 17 18, f r) + (∑ r ∈ revPair20 18 19, f r) := by
  have hAB : (∑ r ∈ witness20Reactions, f r) =
      (∑ r ∈ witness20ABPart false, f r) + (∑ r ∈ witness20ABPart true, f r) :=
    Finset.sum_union (sharpnessWitness20AB.pairwise_disjoint (by decide : false ≠ true))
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
  rw [hAB, sum_witness20ABPart_false, hB]; simp only [witness20FidPart]; ring

private lemma sum_acrPair20_rate (x : Fin 20 → ℝ) (s k : Fin 20) :
    (∑ r ∈ acrPair20 k, (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s) =
      if s = k then 1 - (x k) ^ 2 else 0 := by
  rw [acrPair20, Finset.sum_pair (fun h ↦ two20_ne_zero k (congrArg Prod.fst h).symm)]
  simp only [ReactionNetwork.reactionVector_apply, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, one_mul, unit20, two20]
  have hprod : (∏ j : Fin 20, x j ^ (if j = k then 2 else 0)) = (x k) ^ 2 := by
    rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ k) h)]; simp
  rw [hprod]; (split_ifs <;> norm_num); ring

private lemma sum_revPair20_rate (x : Fin 20 → ℝ) (s : Fin 20) {a b : Fin 20} (hab : a ≠ b) :
    (∑ r ∈ revPair20 a b, (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s) =
      (if s = b then x a - x b else 0) + (if s = a then x b - x a else 0) := by
  rw [revPair20, Finset.sum_pair (fun h ↦ hab (unit20_injective (congrArg Prod.fst h)))]
  have hp : ∀ u, (∏ j : Fin 20, x j ^ unit20 u j) = x u := fun u ↦ by
    rw [Finset.prod_eq_single u (fun j _ hj ↦ by simp [unit20, hj])
      (fun h ↦ absurd (Finset.mem_univ u) h)]; simp [unit20]
  rw [hp, hp]; simp only [ReactionNetwork.reactionVector_apply, unit20]
  split_ifs <;> subst_vars <;> norm_num <;> ring

private lemma hsq_one_iff (y : ℝ) (hy : 0 < y) : 1 - y ^ 2 = 0 ↔ y = 1 :=
  ⟨fun h ↦ by rcases mul_eq_zero.mp (by linarith : (y - 1) * (y + 1) = 0) with h1 | h2 <;>
    linarith, fun h ↦ by rw [h]; norm_num⟩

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
        | 0 => 1 - (x 0) ^ 2 | 1 => 1 - (x 1) ^ 2 | 2 => 1 - (x 2) ^ 2
        | 3 => 1 - (x 3) ^ 2 | 4 => 1 - (x 4) ^ 2 | 5 => 1 - (x 5) ^ 2
        | 6 => x 7 - x 6 | 7 => x 6 + x 8 - 2 * x 7 | 8 => x 7 + x 9 - 2 * x 8
        | 9 => x 8 + x 10 - 2 * x 9 | 10 => x 9 + x 13 - 2 * x 10
        | 11 => 1 - (x 11) ^ 2 | 12 => 1 - (x 12) ^ 2 | 13 => x 10 + x 14 - 2 * x 13
        | 14 => x 13 + x 15 - 2 * x 14 | 15 => x 14 + x 16 - 2 * x 15
        | 16 => x 15 + x 17 - 2 * x 16 | 17 => x 16 + x 18 - 2 * x 17
        | 18 => x 17 + x 19 - 2 * x 18 | 19 => x 18 - x 19 | _ => 0 := by
    intro s; rw [ReactionNetwork.speciesRate_apply]
    have hrate1 : ∀ r : ↥sharpnessWitness20.reactions,
        sharpnessWitness20Kinetics.toPowerLawKinetics.rate x r = ∏ j : Fin 20, x j ^ r.1.1 j :=
      fun r ↦ by rw [MassActionKinetics.rate_eq_prod_pow]; change (1 : ℝ) * _ = _; rw [one_mul]
    simp_rw [hrate1]
    change (∑ r ∈ witness20Reactions.attach,
      (∏ j : Fin 20, x j ^ r.1.1 j) * ReactionNetwork.reactionVector r.1 s) = _
    rw [Finset.sum_attach witness20Reactions
      (fun r ↦ (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s),
      sum_witness20Reactions]
    simp only [sum_acrPair20_rate, sum_revPair20_rate _ _ (by decide : (6 : Fin 20) ≠ 7),
      sum_revPair20_rate _ _ (by decide : (7 : Fin 20) ≠ 8),
      sum_revPair20_rate _ _ (by decide : (8 : Fin 20) ≠ 9),
      sum_revPair20_rate _ _ (by decide : (9 : Fin 20) ≠ 10),
      sum_revPair20_rate _ _ (by decide : (10 : Fin 20) ≠ 13),
      sum_revPair20_rate _ _ (by decide : (13 : Fin 20) ≠ 14),
      sum_revPair20_rate _ _ (by decide : (14 : Fin 20) ≠ 15),
      sum_revPair20_rate _ _ (by decide : (15 : Fin 20) ≠ 16),
      sum_revPair20_rate _ _ (by decide : (16 : Fin 20) ≠ 17),
      sum_revPair20_rate _ _ (by decide : (17 : Fin 20) ≠ 18),
      sum_revPair20_rate _ _ (by decide : (18 : Fin 20) ≠ 19)]
    fin_cases s <;> norm_num <;> ring
  constructor
  · intro h0
    have hm := fun s ↦ (hrate s).symm.trans (congrFun h0 s)
    simp only [Pi.zero_apply] at hm
    refine ⟨fun s hmem ↦ ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(hsq_one_iff _ (hx 0)).mp (hm 0), (hsq_one_iff _ (hx 1)).mp (hm 1),
        (hsq_one_iff _ (hx 2)).mp (hm 2), (hsq_one_iff _ (hx 3)).mp (hm 3),
        (hsq_one_iff _ (hx 4)).mp (hm 4), (hsq_one_iff _ (hx 5)).mp (hm 5),
        (hsq_one_iff _ (hx 11)).mp (hm 11), (hsq_one_iff _ (hx 12)).mp (hm 12)]
    · have h6 : x 7 - x 6 = 0 := hm 6; have h7 : x 6 + x 8 - 2 * x 7 = 0 := hm 7
      have h8 : x 7 + x 9 - 2 * x 8 = 0 := hm 8; have h9 : x 8 + x 10 - 2 * x 9 = 0 := hm 9
      have h10 : x 9 + x 13 - 2 * x 10 = 0 := hm 10; have h13 : x 10 + x 14 - 2 * x 13 = 0 := hm 13
      have h14 : x 13 + x 15 - 2 * x 14 = 0 := hm 14; have h15 : x 14 + x 16 - 2 * x 15 = 0 := hm 15
      have h16 : x 15 + x 17 - 2 * x 16 = 0 := hm 16; have h17 : x 16 + x 18 - 2 * x 17 = 0 := hm 17
      have h18 : x 17 + x 19 - 2 * x 18 = 0 := hm 18
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hacr, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
    ext s; rw [hrate s]
    fin_cases s <;>
      first | exact (hsq_one_iff _ (hx _)).mpr (hacr _ (by decide)) | (norm_num; linarith)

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
    exact ⟨fun s ↦ by split_ifs <;> norm_num, fun s hs ↦ by simp [hs], by norm_num⟩
  refine ⟨⟨_, h1_mem⟩, ?_⟩
  classical
  rw [ReactionNetwork.numACRSpecies_def]
  have hfilt : (Finset.univ.filter fun X : Fin 20 ↦
      sharpnessWitness20.HasACR sharpnessWitness20Kinetics.toPowerLawKinetics.rate X) =
      ({0, 1, 2, 3, 4, 5, 11, 12} : Finset (Fin 20)) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hX; by_contra hnot; have heq := hX.2 _ h1_mem _ h2_mem; simp [hnot] at heq
    · intro hX; refine ⟨⟨_, h1_mem⟩, fun x hx y hy ↦ ?_⟩
      rw [(witness20_posEquilibria_iff x).mp hx |>.2.1 X hX,
        (witness20_posEquilibria_iff y).mp hy |>.2.1 X hX]
  rw [hfilt]; decide

private lemma rv_zero_unit20 (k : Fin 20) :
    ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 k) = Pi.single k (1 : ℝ) := by
  ext s; simp [ReactionNetwork.reactionVector_apply, unit20, Pi.single_apply]

private lemma rv_two_unit20 (k : Fin 20) :
    ReactionNetwork.reactionVector (two20 k, unit20 k) = -Pi.single k (1 : ℝ) := by
  ext s; simp [ReactionNetwork.reactionVector_apply, unit20, two20, Pi.single_apply]
  split_ifs <;> norm_num

private lemma rv_rev_unit20 (a b : Fin 20) :
    ReactionNetwork.reactionVector (unit20 a, unit20 b) =
      Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ) := by
  ext s; simp [ReactionNetwork.reactionVector_apply, unit20, Pi.single_apply]

private def sumZeroSub (C O : Finset (Fin 20)) : Submodule ℝ (Fin 20 → ℝ) where
  carrier := {w | ∑ s ∈ C, w s = 0 ∧ ∀ s ∈ O, w s = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
    ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, ha1, hb1, add_zero],
     fun s hs ↦ by simp only [Pi.add_apply, ha2 s hs, hb2 s hs, add_zero]⟩
  smul_mem' := fun c {a} ⟨ha1, ha2⟩ ↦
    ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha1, mul_zero],
     fun s hs ↦ by simp only [Pi.smul_apply, smul_eq_mul, ha2 s hs, mul_zero]⟩

private lemma rank_embedded_acrPair20
    {R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))}
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty)
    {k : Fin 20} (hR : R' = acrPair20 k) :
    (sharpnessWitness20.embeddedSubnetwork R' hsub hne).rank = 1 := by
  rw [ReactionNetwork.rank_def]
  have hsp : (sharpnessWitness20.embeddedSubnetwork R' hsub hne).stoichSubspace =
      Submodule.span ℝ {Pi.single k (1 : ℝ)} := by
    apply le_antisymm
    · rw [ReactionNetwork.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      rw [ReactionNetwork.embeddedSubnetwork_reactions, hR, acrPair20,
        mem_coe, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · rw [rv_zero_unit20]; exact Submodule.subset_span (Set.mem_singleton _)
      · rw [rv_two_unit20]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, ← rv_zero_unit20 k]
      exact ReactionNetwork.reactionVector_mem_stoichSubspace _
        (by rw [ReactionNetwork.embeddedSubnetwork_reactions, hR, acrPair20]; simp)
  rw [hsp, finrank_span_singleton (fun h ↦ by have := congrFun h k; simp at this)]

private lemma rank_embedded_revPair20
    {R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))}
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty)
    {a b : Fin 20} (hab : a ≠ b) (hR : R' = revPair20 a b) :
    (sharpnessWitness20.embeddedSubnetwork R' hsub hne).rank = 1 := by
  rw [ReactionNetwork.rank_def]
  have hsp : (sharpnessWitness20.embeddedSubnetwork R' hsub hne).stoichSubspace =
      Submodule.span ℝ {Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ)} := by
    apply le_antisymm
    · rw [ReactionNetwork.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      rw [ReactionNetwork.embeddedSubnetwork_reactions, hR, revPair20,
        mem_coe, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · rw [rv_rev_unit20]; exact Submodule.subset_span (Set.mem_singleton _)
      · rw [rv_rev_unit20]
        have hmem := neg_mem (Submodule.subset_span (R := ℝ) (Set.mem_singleton
          (Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ) : Fin 20 → ℝ)))
        rwa [neg_sub] at hmem
    · rw [Submodule.span_singleton_le_iff_mem, ← rv_rev_unit20 a b]
      exact ReactionNetwork.reactionVector_mem_stoichSubspace _
        (by rw [ReactionNetwork.embeddedSubnetwork_reactions, hR, revPair20]; simp)
  rw [hsp, finrank_span_singleton (fun h ↦ by have := congrFun h b; simp [hab.symm] at this)]

private lemma finrank_sumZeroSub {C O : Finset (Fin 20)} {k₀ : Fin 20}
    (hkC : k₀ ∈ C) (hkO : k₀ ∉ O) (hdisj : Disjoint C O) :
    Module.finrank ℝ (sumZeroSub C O) = ((Finset.univ \ O).erase k₀).card := by
  let keep : Finset (Fin 20) := (Finset.univ \ O).erase k₀
  have hkeep_mem : ∀ {s : Fin 20}, s ∈ keep ↔ s ∉ O ∧ s ≠ k₀ := fun {s} ↦ by
    simp [keep, Finset.mem_erase, Finset.mem_sdiff, and_comm]
  have hk_nmem : k₀ ∉ keep := fun h ↦ (hkeep_mem.mp h).2 rfl
  let f : (↥keep → ℝ) → (Fin 20 → ℝ) := fun u s ↦
    if hs : s ∈ keep then u ⟨s, hs⟩
    else if s = k₀ then -(∑ t ∈ C.erase k₀, if ht : t ∈ keep then u ⟨t, ht⟩ else 0) else 0
  have hf_mem : ∀ u, f u ∈ sumZeroSub C O := fun u ↦ by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [← Finset.add_sum_erase C (f u) hkC]
      have hk0 : f u k₀ = -(∑ t ∈ C.erase k₀, if ht : t ∈ keep then u ⟨t, ht⟩ else 0) := by
        simp [f, hk_nmem]
      have hrest : ∑ s ∈ C.erase k₀, f u s =
          ∑ t ∈ C.erase k₀, if ht : t ∈ keep then u ⟨t, ht⟩ else 0 := Finset.sum_congr rfl
        fun s hs ↦ by by_cases hsk : s ∈ keep <;> simp [f, hsk, (Finset.mem_erase.mp hs).1]
      rw [hk0, hrest, neg_add_cancel]
    · have hs_nkeep : s ∉ keep := fun h ↦ (hkeep_mem.mp h).1 hs
      have hs_ne : s ≠ k₀ := fun h ↦ hkO (h ▸ hs)
      simp [f, hs_nkeep, hs_ne]
  let e : sumZeroSub C O ≃ₗ[ℝ] (↥keep → ℝ) :=
    { toFun := fun w i ↦ w.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun u ↦ ⟨f u, hf_mem u⟩,
      left_inv := fun ⟨w, hwC, hwO⟩ ↦ Subtype.ext <| funext fun s ↦ by
        change f (fun i : ↥keep ↦ w i.1) s = w s
        by_cases hs : s ∈ keep
        · simp [f, hs]
        · have hs' : s ∈ O ∨ s = k₀ := by by_contra h; push Not at h; exact hs (hkeep_mem.mpr h)
          rcases hs' with hsO | hsk
          · have hne : s ≠ k₀ := fun h ↦ hkO (h ▸ hsO); simp [f, hs, hne, hwO s hsO]
          · rw [hsk]; have hsum0 : ∑ t ∈ C, w t = 0 := hwC
            rw [← Finset.add_sum_erase C w hkC] at hsum0
            have hcon : ∑ t ∈ C.erase k₀, (if ht : t ∈ keep then w t else 0) =
                ∑ t ∈ C.erase k₀, w t := Finset.sum_congr rfl fun t ht ↦ by
              simp [hkeep_mem.mpr ⟨Finset.disjoint_left.mp hdisj (Finset.erase_subset _ _ ht),
                (Finset.mem_erase.mp ht).1⟩]
            simp only [f, hk_nmem, ↓reduceDIte, ↓reduceIte]; rw [hcon]; linarith
      right_inv := fun u ↦ by ext i; simp [f, i.2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma rv_acrPair20_mem_sumZeroSub {C O : Finset (Fin 20)} {s : Fin 20}
    (hsC : s ∉ C) (hsO : s ∉ O) {r : (Fin 20 → ℕ) × (Fin 20 → ℕ)} (hr : r ∈ acrPair20 s) :
    ReactionNetwork.reactionVector r ∈ sumZeroSub C O := by
  have hsingle : Pi.single s (1 : ℝ) ∈ sumZeroSub C O :=
    ⟨Finset.sum_eq_zero fun t ht ↦ Pi.single_eq_of_ne (fun (h : t = s) ↦ hsC (h ▸ ht)) _,
     fun t ht ↦ Pi.single_eq_of_ne (fun (h : t = s) ↦ hsO (h ▸ ht)) _⟩
  simp only [acrPair20, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · rwa [rv_zero_unit20]
  · rw [rv_two_unit20]; exact Submodule.neg_mem _ hsingle

private lemma rv_revPair20_mem_sumZeroSub {C O : Finset (Fin 20)} {a b : Fin 20}
    (habC : a ∈ C ↔ b ∈ C) (haO : a ∉ O) (hbO : b ∉ O)
    {r : (Fin 20 → ℕ) × (Fin 20 → ℕ)} (hr : r ∈ revPair20 a b) :
    ReactionNetwork.reactionVector r ∈ sumZeroSub C O := by
  have hsum1 : ∀ x : Fin 20, (∑ t ∈ C, Pi.single x (1 : ℝ) t) = if x ∈ C then 1 else 0 := by
    intro x; split_ifs with hx
    · rw [Finset.sum_eq_single x (fun _ _ ht ↦ Pi.single_eq_of_ne ht _)
        (fun h ↦ absurd hx h), Pi.single_eq_same]
    · exact Finset.sum_eq_zero fun t ht ↦ Pi.single_eq_of_ne (fun (h : t = x) ↦ hx (h ▸ ht)) _
  have hdiff : Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ) ∈ sumZeroSub C O := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum1, habC, sub_self]
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne (fun (h : t = b) ↦ hbO (h ▸ ht)),
        Pi.single_eq_of_ne (fun (h : t = a) ↦ haO (h ▸ ht)), sub_zero]
  simp only [revPair20, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · rwa [rv_rev_unit20]
  · rw [rv_rev_unit20, ← neg_sub]; exact Submodule.neg_mem _ hdiff

private lemma sharpnessWitness20Fid_zero_stoich :
    (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20Fid.part 0)
      (sharpnessWitness20Fid.subset 0) (sharpnessWitness20Fid.nonempty 0)).stoichSubspace =
    sumZeroSub {6, 7, 8, 9, 10} {11, 12, 13, 14, 15, 16, 17, 18, 19} := by
  let C : Finset (Fin 20) := {6, 7, 8, 9, 10}
  let N0 := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20Fid.part 0)
    (sharpnessWitness20Fid.subset 0) (sharpnessWitness20Fid.nonempty 0)
  apply le_antisymm
  · rw [N0.stoichSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    change r ∈ witness20FidPart 0 at hr
    simp only [witness20FidPart, Finset.mem_union] at hr
    rcases hr with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
      first | exact rv_acrPair20_mem_sumZeroSub (by decide) (by decide) h
            | exact rv_revPair20_mem_sumZeroSub (by decide) (by decide) (by decide) h
  · intro w ⟨hwsum, hw0⟩
    have h_acr : ∀ s ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 20)),
        w s • ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 s) ∈
          N0.stoichSubspace := fun s hs ↦ Submodule.smul_mem _ _
      (N0.reactionVector_mem_stoichSubspace (by
        change (0, unit20 s) ∈ witness20FidPart 0
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [witness20FidPart, Finset.mem_union, acrPair20, mem_insert, mem_singleton];
           tauto)))
    have h_rev : ∀ a b : Fin 20, (unit20 a, unit20 b) ∈ witness20FidPart 0 → ∀ c : ℝ,
        c • ReactionNetwork.reactionVector (unit20 a, unit20 b) ∈ N0.stoichSubspace :=
      fun a b hab c ↦ Submodule.smul_mem _ _ (N0.reactionVector_mem_stoichSubspace hab)
    let p6 := w 6; let p7 := p6 + w 7; let p8 := p7 + w 8; let p9 := p8 + w 9
    let v : Fin 20 → ℝ :=
      (∑ s ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 20)),
        w s • ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 s)) +
      p6 • ReactionNetwork.reactionVector (unit20 7, unit20 6) +
      p7 • ReactionNetwork.reactionVector (unit20 8, unit20 7) +
      p8 • ReactionNetwork.reactionVector (unit20 9, unit20 8) +
      p9 • ReactionNetwork.reactionVector (unit20 10, unit20 9)
    have hv_mem : v ∈ N0.stoichSubspace := by
      have hsub : ∀ {S : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))},
          (S = revPair20 6 7 ∨ S = revPair20 7 8 ∨ S = revPair20 8 9 ∨ S = revPair20 9 10) →
          S ⊆ witness20FidPart 0 := by
        rintro S (rfl | rfl | rfl | rfl) _ _ <;>
          (simp only [witness20FidPart, Finset.mem_union]; tauto)
      have hm : ∀ a b, revPair20 a b ⊆ witness20FidPart 0 →
          (unit20 b, unit20 a) ∈ witness20FidPart 0 := fun a b hab ↦ hab (by simp [revPair20])
      exact add_mem (add_mem (add_mem (add_mem (Submodule.sum_mem _ h_acr)
        (h_rev 7 6 (hm 6 7 (hsub (Or.inl rfl))) p6))
        (h_rev 8 7 (hm 7 8 (hsub (Or.inr (Or.inl rfl)))) p7))
        (h_rev 9 8 (hm 8 9 (hsub (Or.inr (Or.inr (Or.inl rfl))))) p8))
        (h_rev 10 9 (hm 9 10 (hsub (Or.inr (Or.inr (Or.inr rfl))))) p9)
    have hv_eq : w = v := by
      change ∑ s ∈ C, w s = 0 at hwsum; dsimp [C] at hwsum
      repeat' rw [Finset.sum_insert (by decide)] at hwsum
      rw [Finset.sum_singleton] at hwsum
      let e : Fin 20 → Fin 20 → ℝ := fun k ↦ Pi.single k 1
      have hv_simp : ∀ i : Fin 20, v i = w 0 * e 0 i + w 1 * e 1 i + w 2 * e 2 i +
          w 3 * e 3 i + w 4 * e 4 i + w 5 * e 5 i + p6 * (e 6 i - e 7 i) +
          p7 * (e 7 i - e 8 i) + p8 * (e 8 i - e 9 i) + p9 * (e 9 i - e 10 i) := fun i ↦ by
        simp only [v, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          rv_zero_unit20, rv_rev_unit20, Pi.sub_apply]
        repeat' rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; ring
      ext i; rw [hv_simp]; dsimp only [p6, p7, p8, p9]
      fin_cases i <;> simp only [e, Pi.single_apply] <;> norm_num <;>
        first | exact hw0 _ (by decide) | linarith
    rwa [hv_eq]

private lemma sharpnessWitness20Fid_zero_rank :
    (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20Fid.part 0)
      (sharpnessWitness20Fid.subset 0) (sharpnessWitness20Fid.nonempty 0)).rank = 10 := by
  rw [ReactionNetwork.rank_def, sharpnessWitness20Fid_zero_stoich,
    finrank_sumZeroSub (by decide : (10 : Fin 20) ∈ ({6, 7, 8, 9, 10} : Finset (Fin 20)))
      (by decide) (by decide)]
  decide

private lemma sharpnessWitness20AB_false_stoich :
    (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part false)
      (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)).stoichSubspace =
    sumZeroSub {6, 7, 8, 9, 10} {13, 14, 15, 16, 17, 18, 19} := by
  let C : Finset (Fin 20) := {6, 7, 8, 9, 10}
  let N0 := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20Fid.part 0)
    (sharpnessWitness20Fid.subset 0) (sharpnessWitness20Fid.nonempty 0)
  let NA := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part false)
    (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)
  apply le_antisymm
  · rw [NA.stoichSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    change r ∈ witness20ABPart false at hr
    simp only [witness20ABPart, witness20FidPart, Finset.mem_union] at hr
    rcases hr with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
      first | exact rv_acrPair20_mem_sumZeroSub (by decide) (by decide) h
            | exact rv_revPair20_mem_sumZeroSub (by decide) (by decide) (by decide) h
  · intro w ⟨hwsum, hw0⟩
    have h0_le : N0.stoichSubspace ≤ NA.stoichSubspace := by
      rw [N0.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      exact NA.reactionVector_mem_stoichSubspace (by
        change r ∈ witness20ABPart false
        simp only [witness20ABPart, Finset.mem_union]
        exact Or.inl (Or.inl hr))
    have hacr_mem : ∀ k ∈ ({11, 12} : Finset (Fin 20)),
        w k • ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 k) ∈
          NA.stoichSubspace := fun k hk ↦ Submodule.smul_mem _ _ <|
      NA.reactionVector_mem_stoichSubspace <| by
        change (0, unit20 k) ∈ witness20ABPart false
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl <;> (simp only [witness20ABPart, witness20FidPart,
          Finset.mem_union, acrPair20, mem_insert, mem_singleton]; tauto)
    let u : Fin 20 → ℝ := w -
      w 11 • ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 11) -
      w 12 • ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 12)
    have hu_mem : u ∈ N0.stoichSubspace := by
      rw [sharpnessWitness20Fid_zero_stoich]; refine ⟨?_, fun s hs ↦ ?_⟩
      · exact (Finset.sum_congr rfl fun s hs ↦ by
          simp [u, rv_zero_unit20, show s ≠ 11 from fun h ↦ absurd (h ▸ hs) (by decide),
            show s ≠ 12 from fun h ↦ absurd (h ▸ hs) (by decide)]).trans hwsum
      · simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | hrest
        · simp [u, rv_zero_unit20]
        · simp [u, rv_zero_unit20]
        · have hmem : s ∈ ({13, 14, 15, 16, 17, 18, 19} : Finset (Fin 20)) := by
            simp only [mem_insert, mem_singleton]; exact hrest
          simp [u, rv_zero_unit20, show s ≠ 11 from fun h ↦ absurd (h ▸ hmem) (by decide),
            show s ≠ 12 from fun h ↦ absurd (h ▸ hmem) (by decide), hw0 s hmem]
    have hwu : w = u + w 11 • ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 11) +
        w 12 • ReactionNetwork.reactionVector ((0 : Fin 20 → ℕ), unit20 12) := by
      ext i; simp [u]; ring
    rw [hwu]
    exact add_mem (add_mem (h0_le hu_mem) (hacr_mem 11 (by decide))) (hacr_mem 12 (by decide))

private lemma sharpnessWitness20AB_false_rank :
    (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part false)
      (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)).rank = 12 := by
  rw [ReactionNetwork.rank_def, sharpnessWitness20AB_false_stoich,
    finrank_sumZeroSub (by decide : (10 : Fin 20) ∈ ({6, 7, 8, 9, 10} : Finset (Fin 20)))
      (by decide) (by decide)]
  decide

private lemma sharpnessWitness20AB_true_stoich :
    (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part true)
      (sharpnessWitness20AB.subset true) (sharpnessWitness20AB.nonempty true)).stoichSubspace =
    sumZeroSub {10, 13, 14, 15, 16, 17, 18, 19} {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12} := by
  let C : Finset (Fin 20) := {10, 13, 14, 15, 16, 17, 18, 19}
  let NB := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part true)
    (sharpnessWitness20AB.subset true) (sharpnessWitness20AB.nonempty true)
  apply le_antisymm
  · rw [NB.stoichSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    change r ∈ witness20ABPart true at hr
    simp only [witness20ABPart, witness20FidPart, Finset.mem_union] at hr
    rcases hr with ((((((h | h) | h) | h) | h) | h) | h) <;>
      exact rv_revPair20_mem_sumZeroSub (by decide) (by decide) (by decide) h
  · intro w ⟨hwsum, hw0⟩
    have h_rev : ∀ a b : Fin 20, (unit20 a, unit20 b) ∈ witness20ABPart true → ∀ c : ℝ,
        c • ReactionNetwork.reactionVector (unit20 a, unit20 b) ∈ NB.stoichSubspace :=
      fun a b hab c ↦ Submodule.smul_mem _ _ (NB.reactionVector_mem_stoichSubspace hab)
    let p10 := w 10; let p13 := p10 + w 13; let p14 := p13 + w 14
    let p15 := p14 + w 15; let p16 := p15 + w 16; let p17 := p16 + w 17
    let p18 := p17 + w 18
    let v : Fin 20 → ℝ :=
      p10 • ReactionNetwork.reactionVector (unit20 13, unit20 10) +
      p13 • ReactionNetwork.reactionVector (unit20 14, unit20 13) +
      p14 • ReactionNetwork.reactionVector (unit20 15, unit20 14) +
      p15 • ReactionNetwork.reactionVector (unit20 16, unit20 15) +
      p16 • ReactionNetwork.reactionVector (unit20 17, unit20 16) +
      p17 • ReactionNetwork.reactionVector (unit20 18, unit20 17) +
      p18 • ReactionNetwork.reactionVector (unit20 19, unit20 18)
    have hsub : ∀ {S : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))},
        (S = revPair20 10 13 ∨ S = revPair20 13 14 ∨ S = revPair20 14 15 ∨ S = revPair20 15 16 ∨
          S = revPair20 16 17 ∨ S = revPair20 17 18 ∨ S = revPair20 18 19) →
        S ⊆ witness20ABPart true := by
      rintro S (rfl | rfl | rfl | rfl | rfl | rfl | rfl) _ _ <;>
        (simp only [witness20ABPart, witness20FidPart, Finset.mem_union]; tauto)
    have hmem : ∀ a b, revPair20 a b ⊆ witness20ABPart true →
        (unit20 b, unit20 a) ∈ witness20ABPart true := fun a b hab ↦ hab (by simp [revPair20])
    have hv_mem : v ∈ NB.stoichSubspace := add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (h_rev 13 10 (hmem 10 13 (hsub (Or.inl rfl))) p10)
      (h_rev 14 13 (hmem 13 14 (hsub (Or.inr (Or.inl rfl)))) p13))
      (h_rev 15 14 (hmem 14 15 (hsub (Or.inr (Or.inr (Or.inl rfl))))) p14))
      (h_rev 16 15 (hmem 15 16 (hsub (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) p15))
      (h_rev 17 16 (hmem 16 17 (hsub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) p16))
      (h_rev 18 17 (hmem 17 18 (hsub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        p17))
      (h_rev 19 18 (hmem 18 19 (hsub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
        p18)
    have hv_eq : w = v := by
      change ∑ s ∈ C, w s = 0 at hwsum; dsimp [C] at hwsum
      repeat' rw [Finset.sum_insert (by decide)] at hwsum
      rw [Finset.sum_singleton] at hwsum
      ext i; fin_cases i <;>
        simp only [v, p10, p13, p14, p15, p16, p17, p18, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          rv_rev_unit20, Pi.sub_apply, Pi.single_apply] <;> norm_num <;>
        first | exact hw0 _ (by decide) | linarith
    rwa [hv_eq]

private lemma sharpnessWitness20AB_true_rank :
    (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part true)
      (sharpnessWitness20AB.subset true) (sharpnessWitness20AB.nonempty true)).rank = 7 := by
  rw [ReactionNetwork.rank_def, sharpnessWitness20AB_true_stoich,
    finrank_sumZeroSub (by decide : (19 : Fin 20) ∈ ({10, 13, 14, 15, 16, 17, 18, 19} :
      Finset (Fin 20))) (by decide) (by decide)]
  decide

private lemma sharpnessWitness20_rank_eq : sharpnessWitness20.rank = 19 := by
  let C : Finset (Fin 20) := {6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19}
  let NA := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part false)
    (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)
  let NB := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part true)
    (sharpnessWitness20AB.subset true) (sharpnessWitness20AB.nonempty true)
  have hstoich : sharpnessWitness20.stoichSubspace = sumZeroSub C ∅ := by
    apply le_antisymm
    · rw [sharpnessWitness20.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      rcases Finset.mem_union.mp hr with hA | hB
      · have hw := NA.reactionVector_mem_stoichSubspace hA
        rw [sharpnessWitness20AB_false_stoich] at hw
        refine ⟨?_, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
        rw [show C = {6, 7, 8, 9, 10} ∪ {13, 14, 15, 16, 17, 18, 19} from by decide,
          Finset.sum_union (by decide), hw.1, Finset.sum_eq_zero fun s hs ↦ hw.2 s hs, add_zero]
      · have hw := NB.reactionVector_mem_stoichSubspace hB
        rw [sharpnessWitness20AB_true_stoich] at hw
        refine ⟨?_, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
        rw [show C = {6, 7, 8, 9} ∪ {10, 13, 14, 15, 16, 17, 18, 19} from by decide,
          Finset.sum_union (by decide), Finset.sum_eq_zero fun s hs ↦ hw.2 s
            (Finset.subset_iff.mp (by decide : ({6, 7, 8, 9} : Finset (Fin 20)) ⊆
              {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12}) hs), hw.1, zero_add]
    · intro w ⟨hwsum, _⟩
      have hA_le : NA.stoichSubspace ≤ sharpnessWitness20.stoichSubspace :=
        sharpnessWitness20.embeddedSubnetwork_stoichSubspace_le _ _ _
      have hB_le : NB.stoichSubspace ≤ sharpnessWitness20.stoichSubspace :=
        sharpnessWitness20.embeddedSubnetwork_stoichSubspace_le _ _ _
      let wA : Fin 20 → ℝ := fun s ↦
        if s = 10 then -(w 6 + w 7 + w 8 + w 9) else if 13 ≤ s.1 then 0 else w s
      have hwA_mem : wA ∈ NA.stoichSubspace := by
        rw [sharpnessWitness20AB_false_stoich]; refine ⟨?_, fun s hs ↦ ?_⟩
        · repeat' rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton]; simp [wA]
        · simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wA]
      have hwB_mem : w - wA ∈ NB.stoichSubspace := by
        rw [sharpnessWitness20AB_true_stoich]; refine ⟨?_, fun s hs ↦ ?_⟩
        · change ∑ s ∈ C, w s = 0 at hwsum; dsimp [C] at hwsum
          repeat' rw [Finset.sum_insert (by decide)] at hwsum
          repeat' rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton] at hwsum ⊢; simp [wA]; linarith
        · simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [wA]
      have hsplit : w = wA + (w - wA) := by ext i; simp
      rw [hsplit]
      exact add_mem (hA_le hwA_mem) (hB_le hwB_mem)
  rw [ReactionNetwork.rank_def, hstoich,
    finrank_sumZeroSub (by decide : (19 : Fin 20) ∈ C) (by decide) (by decide)]
  decide

private lemma sharpnessWitness20Fid_isIndependent : sharpnessWitness20Fid.IsIndependent := by
  rw [ReactionNetwork.ReactionDecomposition.isIndependent_iff, sharpnessWitness20_rank_eq]
  have hr : ∀ i : Fin 10,
      (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)).rank =
      if i = 0 then 10 else 1 := by
    intro i; fin_cases i
    · simp [sharpnessWitness20Fid_zero_rank]
    all_goals rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    all_goals first
      | exact rank_embedded_acrPair20 _ _ rfl
      | exact rank_embedded_revPair20 _ _ (by decide) rfl
  simp [hr, Fin.sum_univ_succ]

private lemma sharpnessWitness20AB_isIndependent : sharpnessWitness20AB.IsIndependent := by
  rw [ReactionNetwork.ReactionDecomposition.isIndependent_iff, sharpnessWitness20_rank_eq,
    Fintype.sum_bool, sharpnessWitness20AB_false_rank, sharpnessWitness20AB_true_rank]

/-- Unit-rate mass-action kinetics on any non-embedded subnetwork of `sharpnessWitness20`. -/
@[expose] noncomputable def sharpnessWitness20SubKinetics
    (R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)))
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty) :
    MassActionKinetics (sharpnessWitness20.nonEmbeddedSubnetwork R' hsub hne) where
  rateConst := fun _ ↦ 1
  rateConst_pos := fun _ ↦ one_pos

private lemma witness20_sub_coeff_eq_zero
    {R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))}
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty)
    {r : ↥(sharpnessWitness20.embeddedSubnetwork R' hsub hne).reactions} {s : Fin 20}
    (hs : s ∉ ReactionNetwork.activeSpeciesSet R') : r.1.1 s = 0 :=
  by_contra fun hne0 ↦ hs ⟨r.1.1,
    ReactionNetwork.mem_subnetworkComplexes_iff.mpr ⟨r.1, r.2, Or.inl rfl⟩,
    Nat.pos_of_ne_zero hne0⟩

private lemma witness20_subKinetics_dep
    (R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)))
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty)
    (x y : Fin 20 → ℝ) (hxy : ∀ s ∈ ReactionNetwork.activeSpeciesSet R', x s = y s) :
    (fun r : ↥(sharpnessWitness20.embeddedSubnetwork R' hsub hne).reactions ↦
      sharpnessWitness20Kinetics.toPowerLawKinetics.rate x ⟨r.1, hsub r.2⟩) =
    (fun r : ↥(sharpnessWitness20.embeddedSubnetwork R' hsub hne).reactions ↦
      sharpnessWitness20Kinetics.toPowerLawKinetics.rate y ⟨r.1, hsub r.2⟩) := by
  ext r; rw [MassActionKinetics.rate_eq_prod_pow, MassActionKinetics.rate_eq_prod_pow]
  refine congrArg _ (Finset.prod_congr rfl fun s _ ↦ ?_)
  by_cases hs : s ∈ ReactionNetwork.activeSpeciesSet R'
  · rw [hxy s hs]
  · rw [witness20_sub_coeff_eq_zero hsub hne hs, pow_zero, pow_zero]

private lemma witness20_subKinetics_match
    (R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)))
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty)
    (x : Fin 20 → ℝ)
    (r : ↥(sharpnessWitness20.embeddedSubnetwork R' hsub hne).reactions) :
    let _ : Fintype (ReactionNetwork.ActiveSpecies R') := Fintype.ofFinite _
    sharpnessWitness20Kinetics.toPowerLawKinetics.rate x ⟨r.1, hsub r.2⟩ =
      (sharpnessWitness20SubKinetics R' hsub hne).toPowerLawKinetics.rate (fun s ↦ x s.1)
        ⟨(ReactionNetwork.restrictComplex R' r.1.1, ReactionNetwork.restrictComplex R' r.1.2),
          (sharpnessWitness20.mem_nonEmbeddedSubnetwork_reactions hsub hne).mpr
            ⟨r.1, r.2, rfl⟩⟩ := by
  intro instF
  classical
  rw [MassActionKinetics.rate_eq_prod_pow, MassActionKinetics.rate_eq_prod_pow]
  change (1 : ℝ) * (∏ j : Fin 20, x j ^ r.1.1 j) =
    (1 : ℝ) * (∏ s : ReactionNetwork.ActiveSpecies R',
      x s.1 ^ ReactionNetwork.restrictComplex R' r.1.1 s)
  congr 1
  have hnot : (∏ s ∈ Finset.univ.filter (fun s ↦ s ∉ ReactionNetwork.activeSpeciesSet R'),
      x s ^ r.1.1 s) = 1 := Finset.prod_eq_one fun s hs ↦ by
    rw [witness20_sub_coeff_eq_zero hsub hne (Finset.mem_filter.mp hs).2, pow_zero]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 20))
    (fun s ↦ s ∈ ReactionNetwork.activeSpeciesSet R'), hnot, mul_one]
  refine (Finset.prod_bij (fun (s : ReactionNetwork.ActiveSpecies R') _ ↦ s.1)
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl).symm

private lemma card_activeSpecies_eq {R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))}
    {T : Finset (Fin 20)} (h : ReactionNetwork.activeSpeciesSet R' = (T : Set (Fin 20))) :
    Nat.card (ReactionNetwork.ActiveSpecies R') = T.card := by
  simp only [ReactionNetwork.ActiveSpecies, h, Nat.card_eq_fintype_card,
    Finset.coe_sort_coe, Fintype.card_coe]

private lemma activeSpeciesSet_acrPair20 (k : Fin 20) :
    ReactionNetwork.activeSpeciesSet (acrPair20 k) = (({k} : Finset (Fin 20)) : Set (Fin 20)) := by
  ext s
  simp only [ReactionNetwork.mem_activeSpeciesSet_iff, ReactionNetwork.mem_subnetworkComplexes_iff,
    Finset.coe_singleton, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ by
    subst h; exact ⟨unit20 s, ⟨(0, unit20 s), by simp [acrPair20], Or.inr rfl⟩, by simp [unit20]⟩⟩
  rintro ⟨y, ⟨r, hr, rfl | rfl⟩, hpos⟩ <;>
    (simp only [acrPair20, mem_insert, mem_singleton] at hr;
     rcases hr with rfl | rfl <;> simp only [Pi.zero_apply, unit20, two20] at hpos)
  · exact absurd hpos (Nat.not_lt_zero _)
  all_goals split_ifs at hpos with hsk <;> [exact hsk; exact absurd hpos (Nat.not_lt_zero _)]

private lemma activeSpeciesSet_witness20AB_false :
    ReactionNetwork.activeSpeciesSet (witness20ABPart false) =
      (({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 20)) : Set (Fin 20)) := by
  ext s
  simp only [ReactionNetwork.mem_activeSpeciesSet_iff, ReactionNetwork.mem_subnetworkComplexes_iff,
    Finset.mem_coe]
  constructor
  · rintro ⟨y, ⟨r, hr, hxy⟩, hpos⟩
    simp only [witness20ABPart, witness20FidPart, Finset.mem_union, acrPair20, revPair20,
      mem_insert, mem_singleton] at hr
    rcases hr with (((((((((((hr | hr) | (hr | hr)) | (hr | hr)) | (hr | hr)) | (hr | hr)) |
      (hr | hr)) | (hr | hr)) | (hr | hr)) | (hr | hr)) | (hr | hr)) | (hr | hr)) | (hr | hr) <;>
      · subst hr; rcases hxy with rfl | rfl <;>
          (simp only [unit20, two20, Pi.zero_apply] at hpos;
           try (exfalso; exact Nat.not_lt_zero _ hpos)) <;>
          (split_ifs at hpos with h <;> [(subst h; decide); exact absurd hpos (Nat.not_lt_zero _)])
  · intro hs
    have acr : ∀ k ∈ acrSpecies20, (0, unit20 k) ∈ witness20ABPart false :=
      fun k hk ↦ acrPair20_subset_witness20AB_false hk (by simp [acrPair20])
    have hsub : ∀ {S : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))},
        (S = revPair20 6 7 ∨ S = revPair20 7 8 ∨ S = revPair20 8 9 ∨ S = revPair20 9 10) →
        S ⊆ witness20ABPart false := by
      rintro S (rfl | rfl | rfl | rfl) x hx <;>
        simp only [witness20ABPart, witness20FidPart, Finset.mem_union] <;> tauto
    have hex : ∃ r ∈ witness20ABPart false, r.1 = unit20 s ∨ r.2 = unit20 s := by
      have hmem : ∀ a b, revPair20 a b ⊆ witness20ABPart false →
          (unit20 a, unit20 b) ∈ witness20ABPart false := fun a b h ↦ h (by simp [revPair20])
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨_, acr 0 (by decide), Or.inr rfl⟩, ⟨_, acr 1 (by decide), Or.inr rfl⟩,
        ⟨_, acr 2 (by decide), Or.inr rfl⟩, ⟨_, acr 3 (by decide), Or.inr rfl⟩,
        ⟨_, acr 4 (by decide), Or.inr rfl⟩, ⟨_, acr 5 (by decide), Or.inr rfl⟩,
        ⟨_, hmem 6 7 (hsub (Or.inl rfl)), Or.inl rfl⟩,
        ⟨_, hmem 6 7 (hsub (Or.inl rfl)), Or.inr rfl⟩,
        ⟨_, hmem 7 8 (hsub (Or.inr (Or.inl rfl))), Or.inr rfl⟩,
        ⟨_, hmem 8 9 (hsub (Or.inr (Or.inr (Or.inl rfl)))), Or.inr rfl⟩,
        ⟨_, hmem 9 10 (hsub (Or.inr (Or.inr (Or.inr rfl)))), Or.inr rfl⟩,
        ⟨_, acr 11 (by decide), Or.inr rfl⟩, ⟨_, acr 12 (by decide), Or.inr rfl⟩]
    obtain ⟨r, hr, hor⟩ := hex
    exact ⟨unit20 s, ⟨r, hr, hor⟩, by simp [unit20]⟩

private lemma numACR_embedded_acrPair20
    {R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))}
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty)
    (k : Fin 20) (hR : R' = acrPair20 k) :
    (sharpnessWitness20.embeddedSubnetwork R' hsub hne).numACRSpecies
      (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x ⟨r.1, hsub r.2⟩) = 1 := by
  classical
  let N_emb := sharpnessWitness20.embeddedSubnetwork R' hsub hne
  let K' : (Fin 20 → ℝ) → ↥N_emb.reactions → ℝ :=
    fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x ⟨r.1, hsub r.2⟩
  have hrate : ∀ x : Fin 20 → ℝ, ∀ s : Fin 20,
      N_emb.speciesRate K' x s = if s = k then 1 - (x k) ^ 2 else 0 := by
    intro x s; rw [ReactionNetwork.speciesRate_apply]
    have hrate1 : ∀ r : ↥N_emb.reactions, K' x r = ∏ j : Fin 20, x j ^ r.1.1 j :=
      fun r ↦ by simp [K', sharpnessWitness20Kinetics]
    simp_rw [hrate1]
    change (∑ r ∈ N_emb.reactions.attach,
      (∏ j : Fin 20, x j ^ r.1.1 j) * ReactionNetwork.reactionVector r.1 s) = _
    rw [Finset.sum_attach N_emb.reactions
      (fun r ↦ (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s),
      show N_emb.reactions = acrPair20 k from by simp [N_emb, hR], sum_acrPair20_rate]
  have hpos_iff : ∀ x : Fin 20 → ℝ, x ∈ N_emb.posEquilibria K' ↔
      (∀ s : Fin 20, 0 < x s) ∧ x k = 1 := by
    intro x; rw [ReactionNetwork.mem_posEquilibria_iff]; refine and_congr_right fun hx ↦ ?_
    refine ⟨fun h0 ↦ ?_, fun hxk ↦ by ext s; rw [hrate x s, hxk]; split_ifs <;> norm_num⟩
    have hk0 := (hrate x k).symm.trans (congrFun h0 k)
    simp only [Pi.zero_apply, ite_true] at hk0
    exact (hsq_one_iff _ (hx k)).mp hk0
  have h1_mem : (fun _ : Fin 20 ↦ (1 : ℝ)) ∈ N_emb.posEquilibria K' :=
    (hpos_iff _).mpr ⟨fun _ ↦ zero_lt_one, rfl⟩
  have h2_mem : (fun s : Fin 20 ↦ if s = k then (1 : ℝ) else 2) ∈ N_emb.posEquilibria K' :=
    (hpos_iff _).mpr ⟨fun s ↦ by split_ifs <;> norm_num, by simp⟩
  rw [ReactionNetwork.numACRSpecies_def]
  have hfilt : (Finset.univ.filter fun X : Fin 20 ↦ N_emb.HasACR K' X) = {k} := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_singleton]
    refine ⟨fun hX ↦ by_contra fun hne ↦ by
        have heq := hX.2 _ h1_mem _ h2_mem; simp [hne] at heq,
      ?_⟩
    rintro rfl; refine ⟨⟨_, h1_mem⟩, fun x hx y hy ↦ ?_⟩
    rw [((hpos_iff x).mp hx).2, ((hpos_iff y).mp hy).2]
  rw [hfilt, Finset.card_singleton]

private lemma numACR_embedded_revOnly
    {R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ))}
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty)
    (hrev : ∀ r ∈ R', ∃ a b, a ≠ b ∧ r = (unit20 a, unit20 b))
    (hsymm : ∀ r ∈ R', (r.2, r.1) ∈ R') :
    (sharpnessWitness20.embeddedSubnetwork R' hsub hne).numACRSpecies
      (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x ⟨r.1, hsub r.2⟩) = 0 := by
  classical
  let N_emb := sharpnessWitness20.embeddedSubnetwork R' hsub hne
  let K' : (Fin 20 → ℝ) → ↥N_emb.reactions → ℝ :=
    fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x ⟨r.1, hsub r.2⟩
  have hconst_mem : ∀ c : ℝ, 0 < c → (fun _ : Fin 20 ↦ c) ∈ N_emb.posEquilibria K' := by
    intro c hc; refine ⟨fun _ ↦ hc, ?_⟩; ext s; rw [ReactionNetwork.speciesRate_apply]
    have hrate_c : ∀ r : ↥N_emb.reactions, K' (fun _ ↦ c) r = c := fun r ↦ by
      dsimp only [K']; rw [MassActionKinetics.rate_eq_prod_pow]
      change (1 : ℝ) * (∏ j : Fin 20, c ^ r.1.1 j) = c
      obtain ⟨a, _, _, hr⟩ := hrev r.1 r.2
      rw [hr, Finset.prod_eq_single a (fun _ _ hj ↦ by simp [unit20, hj])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp [unit20]
    simp_rw [hrate_c, ← Finset.mul_sum]
    have hsum0 : ∑ r : ↥N_emb.reactions, ReactionNetwork.reactionVector r.1 s = 0 := by
      change ∑ r ∈ N_emb.reactions.attach, ReactionNetwork.reactionVector r.1 s = 0
      rw [Finset.sum_attach N_emb.reactions (fun r ↦ ReactionNetwork.reactionVector r s)]
      change ∑ r ∈ R', ReactionNetwork.reactionVector r s = 0
      refine Finset.sum_involution (fun r _ ↦ (r.2, r.1))
        (fun r _ ↦ by simp [ReactionNetwork.reactionVector_apply])
        (fun r hr _ heq ↦ let ⟨_, _, hab, h⟩ := hrev r hr
          hab (unit20_injective (congrArg Prod.fst (h ▸ heq)).symm))
        (fun r hr ↦ hsymm r hr) (fun _ _ ↦ rfl)
    rw [hsum0, mul_zero]; rfl
  rw [ReactionNetwork.numACRSpecies_def]
  have hfilt : (Finset.univ.filter fun X : Fin 20 ↦ N_emb.HasACR K' X) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
      have heq := (Finset.mem_filter.mp hX).2.2 _ (hconst_mem 1 one_pos) _ (hconst_mem 2 two_pos)
      norm_num at heq
  rw [hfilt, Finset.card_empty]

private lemma numACR_embedded_witness20AB_false :
    (sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part false)
      (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)).numACRSpecies
      (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
        ⟨r.1, sharpnessWitness20AB.subset false r.2⟩) = 8 := by
  classical
  let N_A := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part false)
    (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)
  let K_A : (Fin 20 → ℝ) → ↥N_A.reactions → ℝ := fun x r ↦
    sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
      ⟨r.1, sharpnessWitness20AB.subset false r.2⟩
  have hrate : ∀ x : Fin 20 → ℝ, ∀ s : Fin 20, N_A.speciesRate K_A x s = match s.1 with
      | 0 => 1 - (x 0) ^ 2 | 1 => 1 - (x 1) ^ 2 | 2 => 1 - (x 2) ^ 2
      | 3 => 1 - (x 3) ^ 2 | 4 => 1 - (x 4) ^ 2 | 5 => 1 - (x 5) ^ 2
      | 6 => x 7 - x 6 | 7 => x 6 + x 8 - 2 * x 7 | 8 => x 7 + x 9 - 2 * x 8
      | 9 => x 8 + x 10 - 2 * x 9 | 10 => x 9 - x 10
      | 11 => 1 - (x 11) ^ 2 | 12 => 1 - (x 12) ^ 2 | _ => 0 := fun x s ↦ by
    rw [ReactionNetwork.speciesRate_apply]
    simp_rw [show ∀ r : ↥N_A.reactions, K_A x r = ∏ j : Fin 20, x j ^ r.1.1 j from
      fun r ↦ by simp [K_A, sharpnessWitness20Kinetics]]
    change (∑ r ∈ N_A.reactions.attach,
      (∏ j : Fin 20, x j ^ r.1.1 j) * ReactionNetwork.reactionVector r.1 s) = _
    rw [Finset.sum_attach N_A.reactions
      (fun r ↦ (∏ j : Fin 20, x j ^ r.1 j) * ReactionNetwork.reactionVector r s),
      show N_A.reactions = witness20ABPart false from rfl, sum_witness20ABPart_false]
    simp only [sum_acrPair20_rate, sum_revPair20_rate _ _ (by decide : (6 : Fin 20) ≠ 7),
      sum_revPair20_rate _ _ (by decide : (7 : Fin 20) ≠ 8),
      sum_revPair20_rate _ _ (by decide : (8 : Fin 20) ≠ 9),
      sum_revPair20_rate _ _ (by decide : (9 : Fin 20) ≠ 10)]
    fin_cases s <;> norm_num <;> ring
  have hpos_iff : ∀ x : Fin 20 → ℝ, x ∈ N_A.posEquilibria K_A ↔ (∀ s : Fin 20, 0 < x s) ∧
      (∀ s ∈ acrSpecies20, x s = 1) ∧ (x 6 = x 7 ∧ x 7 = x 8 ∧ x 8 = x 9 ∧ x 9 = x 10) := by
    intro x; rw [ReactionNetwork.mem_posEquilibria_iff]; refine and_congr_right fun hx ↦ ?_
    constructor
    · intro h0; have hm := fun s ↦ (hrate x s).symm.trans (congrFun h0 s)
      simp only [Pi.zero_apply] at hm
      refine ⟨fun s hmem ↦ ?_, by
        have h6 : x 7 - x 6 = 0 := hm 6; have h7 : x 6 + x 8 - 2 * x 7 = 0 := hm 7
        have h8 : x 7 + x 9 - 2 * x 8 = 0 := hm 8; have h9 : x 8 + x 10 - 2 * x 9 = 0 := hm 9
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      simp only [acrSpecies20, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(hsq_one_iff _ (hx 0)).mp (hm 0), (hsq_one_iff _ (hx 1)).mp (hm 1),
        (hsq_one_iff _ (hx 2)).mp (hm 2), (hsq_one_iff _ (hx 3)).mp (hm 3),
        (hsq_one_iff _ (hx 4)).mp (hm 4), (hsq_one_iff _ (hx 5)).mp (hm 5),
        (hsq_one_iff _ (hx 11)).mp (hm 11), (hsq_one_iff _ (hx 12)).mp (hm 12)]
    · rintro ⟨hacr, c1, c2, c3, c4⟩; ext s; rw [hrate x s]
      fin_cases s <;>
        first | exact (hsq_one_iff _ (hx _)).mpr (hacr _ (by decide)) | (norm_num; linarith) | rfl
  have h1_mem : (fun _ : Fin 20 ↦ (1 : ℝ)) ∈ N_A.posEquilibria K_A :=
    (hpos_iff _).mpr ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ rfl, by norm_num⟩
  have h2_mem : (fun s : Fin 20 ↦ if s ∈ acrSpecies20 then (1 : ℝ) else 2) ∈
      N_A.posEquilibria K_A := (hpos_iff _).mpr ⟨fun s ↦ by split_ifs <;> norm_num,
    fun s hs ↦ by simp [hs], by simp [acrSpecies20]⟩
  rw [ReactionNetwork.numACRSpecies_def]
  have hfilt : (Finset.univ.filter fun X : Fin 20 ↦ N_A.HasACR K_A X) = acrSpecies20 := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hX; by_contra hnot; have heq := hX.2 _ h1_mem _ h2_mem; simp [hnot] at heq
    · intro hX; refine ⟨⟨_, h1_mem⟩, fun x hx y hy ↦ ?_⟩
      rw [(hpos_iff x).mp hx |>.2.1 X hX, (hpos_iff y).mp hy |>.2.1 X hX]
  rw [hfilt]; decide

private lemma witness20_numACR_nonEmbedded_eq
    (R' : Finset ((Fin 20 → ℕ) × (Fin 20 → ℕ)))
    (hsub : R' ⊆ sharpnessWitness20.reactions) (hne : R'.Nonempty) :
    let _ : Fintype (ReactionNetwork.ActiveSpecies R') := Fintype.ofFinite _
    (sharpnessWitness20.nonEmbeddedSubnetwork R' hsub hne).numACRSpecies
      (sharpnessWitness20SubKinetics R' hsub hne).toPowerLawKinetics.rate =
    (sharpnessWitness20.embeddedSubnetwork R' hsub hne).numACRSpecies
      (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x ⟨r.1, hsub r.2⟩) :=
  (numACRSpecies_embeddedSubnetwork_eq_nonEmbedded sharpnessWitness20 R' hsub hne _ _
    (witness20_subKinetics_dep R' hsub hne) (witness20_subKinetics_match R' hsub hne)).2.symm

/-- Complete witness verification for Section 5.3.3: `sharpnessWitness20` together with
`sharpnessWitness20Kinetics`, `sharpnessWitness20Fid`, and `sharpnessWitness20AB` satisfies
every hypothesis of `insulin_fid_and_coarsening_sharpness`, proving joint inhabitation of all
preconditions and realizing all sharpness equalities and strict inequalities. -/
theorem sharpnessWitness20_satisfies_insulin_sharpness :
    sharpnessWitness20Fid.IsIndependent ∧ sharpnessWitness20AB.IsIndependent ∧
    (equilibriaVariation sharpnessWitness20
      sharpnessWitness20Kinetics.toPowerLawKinetics.rate = 3 / 5 ∧
    (∀ i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)),
      let _ : Fintype (ReactionNetwork.ActiveSpecies (sharpnessWitness20Fid.part i)) :=
        Fintype.ofFinite _
      let N_i := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)
      let N_i_non := sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)
      let K_i := (sharpnessWitness20SubKinetics (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)).toPowerLawKinetics.rate
      equilibriaVariation sharpnessWitness20 sharpnessWitness20Kinetics.toPowerLawKinetics.rate <
        equilibriaVariation N_i_non K_i ∧ equilibriaVariation N_i_non K_i = 1 ∧
      equilibriaVariation N_i (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
        ⟨r.1, sharpnessWitness20Fid.subset i r.2⟩) = 1) ∧
    (∀ i ∈ ({1, 9} : Finset (Fin 10)),
      let _ : Fintype (ReactionNetwork.ActiveSpecies (sharpnessWitness20Fid.part i)) :=
        Fintype.ofFinite _
      let N_i := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)
      let N_i_non := sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)
      let K_i := (sharpnessWitness20SubKinetics (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)).toPowerLawKinetics.rate
      equilibriaVariation N_i_non K_i = 0 ∧ 0 < equilibriaVariation sharpnessWitness20
        sharpnessWitness20Kinetics.toPowerLawKinetics.rate ∧
      equilibriaVariation sharpnessWitness20 sharpnessWitness20Kinetics.toPowerLawKinetics.rate <
        equilibriaVariation N_i (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
          ⟨r.1, sharpnessWitness20Fid.subset i r.2⟩) ∧
      equilibriaVariation N_i (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
        ⟨r.1, sharpnessWitness20Fid.subset i r.2⟩) = 19 / 20 ∧
      equilibriaVariation N_i (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
        ⟨r.1, sharpnessWitness20Fid.subset i r.2⟩) - equilibriaVariation N_i_non K_i =
        ((sharpnessWitness20.numSpecies : ℝ) - (N_i_non.numSpecies : ℝ)) /
          (sharpnessWitness20.numSpecies : ℝ)) ∧
    (let _ : Fintype (ReactionNetwork.ActiveSpecies (sharpnessWitness20AB.part false)) :=
       Fintype.ofFinite _
     let N_A := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part false)
       (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)
     let N_A_non := sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20AB.part false)
       (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)
     let K_A := (sharpnessWitness20SubKinetics (sharpnessWitness20AB.part false)
       (sharpnessWitness20AB.subset false)
       (sharpnessWitness20AB.nonempty false)).toPowerLawKinetics.rate
     equilibriaVariation N_A_non K_A = 5 / 13 ∧
     equilibriaVariation N_A_non K_A <
       equilibriaVariation sharpnessWitness20 sharpnessWitness20Kinetics.toPowerLawKinetics.rate ∧
     equilibriaVariation N_A (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
       ⟨r.1, sharpnessWitness20AB.subset false r.2⟩) =
       equilibriaVariation sharpnessWitness20 sharpnessWitness20Kinetics.toPowerLawKinetics.rate) ∧
    (let _ : Fintype (ReactionNetwork.ActiveSpecies (sharpnessWitness20AB.part true)) :=
       Fintype.ofFinite _
     let N_B := sharpnessWitness20.embeddedSubnetwork (sharpnessWitness20AB.part true)
       (sharpnessWitness20AB.subset true) (sharpnessWitness20AB.nonempty true)
     let N_B_non := sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20AB.part true)
       (sharpnessWitness20AB.subset true) (sharpnessWitness20AB.nonempty true)
     let K_B := (sharpnessWitness20SubKinetics (sharpnessWitness20AB.part true)
       (sharpnessWitness20AB.subset true)
       (sharpnessWitness20AB.nonempty true)).toPowerLawKinetics.rate
     equilibriaVariation N_B_non K_B >
       equilibriaVariation sharpnessWitness20 sharpnessWitness20Kinetics.toPowerLawKinetics.rate ∧
     equilibriaVariation N_B_non K_B = 1 ∧
     equilibriaVariation N_B (fun x r ↦ sharpnessWitness20Kinetics.toPowerLawKinetics.rate x
       ⟨r.1, sharpnessWitness20AB.subset true r.2⟩) = 1)) := by
  have ⟨hne, hacr⟩ := sharpnessWitness20_nonempty_and_numACR
  let K_fid (i : Fin 10) := let _ := Fintype.ofFinite (ReactionNetwork.ActiveSpecies
    (sharpnessWitness20Fid.part i))
    (sharpnessWitness20SubKinetics (sharpnessWitness20Fid.part i)
      (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)).toPowerLawKinetics.rate
  let K_AB (b : Bool) := let _ := Fintype.ofFinite (ReactionNetwork.ActiveSpecies
    (sharpnessWitness20AB.part b))
    (sharpnessWitness20SubKinetics (sharpnessWitness20AB.part b)
      (sharpnessWitness20AB.subset b) (sharpnessWitness20AB.nonempty b)).toPowerLawKinetics.rate
  have hcard_fid_one : ∀ i ∈ ({1, 9} : Finset (Fin 10)),
      Nat.card (ReactionNetwork.ActiveSpecies (sharpnessWitness20Fid.part i)) = 1 := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi
    exacts [(card_activeSpecies_eq (activeSpeciesSet_acrPair20 _)).trans (by simp),
      Finset.mem_singleton.mp hi ▸ (card_activeSpecies_eq (activeSpeciesSet_acrPair20 _)).trans
        (by simp)]
  have hacr_fid_one : ∀ i ∈ ({1, 9} : Finset (Fin 10)),
      let _ := Fintype.ofFinite (ReactionNetwork.ActiveSpecies (sharpnessWitness20Fid.part i))
      (sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)).numACRSpecies
        (K_fid i) = 1 := by
    intro i hi instF; rw [witness20_numACR_nonEmbedded_eq]
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact numACR_embedded_acrPair20 _ _ _ rfl
  have hacr_fid_zero : ∀ i ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)),
      let _ := Fintype.ofFinite (ReactionNetwork.ActiveSpecies (sharpnessWitness20Fid.part i))
      (sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20Fid.part i)
        (sharpnessWitness20Fid.subset i) (sharpnessWitness20Fid.nonempty i)).numACRSpecies
        (K_fid i) = 0 := by
    intro i hi instF; rw [witness20_numACR_nonEmbedded_eq]
    refine numACR_embedded_revOnly _ _ ?_ ?_ <;>
      · simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro r hr; simp only [sharpnessWitness20Fid, witness20FidPart, revPair20,
            mem_insert, mem_singleton] at hr ⊢) <;>
          rcases hr with rfl | rfl <;> first | exact ⟨_, _, by decide, rfl⟩ | simp
  have hacr_A :
      let _ := Fintype.ofFinite (ReactionNetwork.ActiveSpecies (sharpnessWitness20AB.part false))
      (sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20AB.part false)
        (sharpnessWitness20AB.subset false) (sharpnessWitness20AB.nonempty false)).numACRSpecies
        (K_AB false) = 8 := by
    intro instF; rw [witness20_numACR_nonEmbedded_eq]; exact numACR_embedded_witness20AB_false
  have hacr_B :
      let _ := Fintype.ofFinite (ReactionNetwork.ActiveSpecies (sharpnessWitness20AB.part true))
      (sharpnessWitness20.nonEmbeddedSubnetwork (sharpnessWitness20AB.part true)
        (sharpnessWitness20AB.subset true) (sharpnessWitness20AB.nonempty true)).numACRSpecies
        (K_AB true) = 0 := by
    intro instF; rw [witness20_numACR_nonEmbedded_eq]
    refine numACR_embedded_revOnly _ _ ?_ ?_ <;>
      · intro r hr; simp only [sharpnessWitness20AB, witness20ABPart, witness20FidPart,
          Finset.mem_union, revPair20, mem_insert, mem_singleton] at hr ⊢
        rcases hr with ((((((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl)) |
          (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl) <;> first | exact ⟨_, _, by decide, rfl⟩ | simp
  exact ⟨sharpnessWitness20Fid_isIndependent, sharpnessWitness20AB_isIndependent,
    insulin_fid_and_coarsening_sharpness sharpnessWitness20Fid sharpnessWitness20Fid_isIndependent
      sharpnessWitness20AB sharpnessWitness20AB_isIndependent hne hacr K_fid K_AB
      (fun _ ↦ witness20_subKinetics_dep _ _ _) (fun _ ↦ witness20_subKinetics_match _ _ _)
      (fun _ ↦ witness20_subKinetics_dep _ _ _) (fun _ ↦ witness20_subKinetics_match _ _ _)
      hcard_fid_one hacr_fid_one hacr_fid_zero
      ((card_activeSpecies_eq activeSpeciesSet_witness20AB_false).trans (by decide)) hacr_A hacr_B⟩
end ConcreteWitness20
end Papers.arxiv_2304_03611
