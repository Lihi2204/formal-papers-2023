module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.LowerBounds.Continuous
public import Papers.arxiv_2303_02131.LowerBounds.Discrete

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.3 Depth Lower Bounds (Lemmas 2.6 & 2.7) and Lightcone Reduction
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix

/-! ### Part 5: Backward Lightcone Reduction and Depth Lower Bounds (Lemmas 2.6 & 2.7) -/

/-- Split a well-formed layer `L` relative to a backward-lightcone qubit set `S`: gates touching `S`
go into `inL`, gates disjoint from `S` go into `outL`, and `S'` adds all wires of gates in `inL`. -/
private def splitLayer {m : ℕ} (L : Layer m) (S : Finset (Fin m)) :
    Layer m × Layer m × Finset (Fin m) :=
  let inL := L.filter fun g => ∃ i : Fin g.arity, g.wires i ∈ S
  let outL := L.filter fun g => ¬∃ i : Fin g.arity, g.wires i ∈ S
  let S' := inL.foldr (fun g acc => (Finset.univ.image g.wires) ∪ acc) S
  (inL, outL, S')

/-- Backward lightcone extraction across a sequence of well-formed layers. -/
private def extractLightcone {m : ℕ} :
    List (Layer m) → Finset (Fin m) → Circuit m × Circuit m × Finset (Fin m)
  | [], S => ([], [], S)
  | L :: Ls, S =>
    let (lcRest, outRest, S_mid) := extractLightcone Ls S
    let (inL, outL, S_new) := splitLayer L S_mid
    (inL ++ lcRest, outL ++ outRest, S_new)

/-- Backward lightcone reduction: for any layered circuit `C : SpacetimeCircuit (n + q)` over any
gate set `B` of gates of arity `≤ 2`, there is a circuit `C_lc : Circuit (n + q)` over `B` of
length `≤ n * 2^C.depth` whose marginal distribution on the `n` data qubits equals that of `C`. -/
theorem lightcone_reduction {n q : ℕ} {B : Set (Σ k, Gate k)}
    (hB2 : ∀ p ∈ B, p.1 ≤ 2) (C : SpacetimeCircuit (n + q)) (hC : C.IsOver B) :
    ∃ C_lc : Circuit (n + q),
      C_lc.IsOver B ∧
      C_lc.length ≤ n * 2 ^ C.depth ∧
      ∀ x : Fin n → Bool,
        marginalProb (Circuit.eval C_lc (ketZero (n + q))) x =
        marginalProb (C.eval (ketZero (n + q))) x := by
  -- Helper: within a single well-formed layer, any gate in inL is disjoint from any gate in outL
  have hlayer_factor : ∀ (L : Layer (n + q)) (S : Finset (Fin (n + q))),
      Layer.WellFormed L → (∀ g ∈ L, g.arity ≤ 2) →
      let (inL, outL, S') := splitLayer L S
      Circuit.matrix L = Circuit.matrix outL * Circuit.matrix inL ∧
      (∀ g ∈ outL, ∀ i : Fin g.arity, g.wires i ∉ S) ∧
      (∀ g ∈ inL, ∀ i : Fin g.arity, g.wires i ∈ S') ∧
      S ⊆ S' ∧
      inL.length ≤ S.card ∧
      S'.card ≤ 2 * S.card := by
    intro L S hwf h2
    dsimp only [splitLayer]
    -- Disjointness between inL and outL comes directly from Layer.WellFormed
    have hdisj_elem : ∀ g₁ ∈ L, ∀ g₂ ∈ L,
        (∃ i : Fin g₁.arity, g₁.wires i ∈ S) →
        (¬∃ j : Fin g₂.arity, g₂.wires j ∈ S) →
        ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := by
      intro g₁ hg₁ g₂ hg₂ h1 h2n i j hEq
      have hne : g₁ ≠ g₂ := fun h => h2n (h ▸ h1)
      -- From pairwise disjointness in L
      have hpw : ∀ {M : Layer (n + q)},
          M.Pairwise (fun a b => ∀ (i : Fin a.arity) (j : Fin b.arity), a.wires i ≠ b.wires j) →
          g₁ ∈ M → g₂ ∈ M → g₁ ≠ g₂ →
          ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := by
        intro M hM; induction M with
        | nil => intro h; cases h
        | cons x M ih =>
          intro h1m h2m hne'
          rcases List.pairwise_cons.mp hM with ⟨hx, hM'⟩
          rcases List.mem_cons.mp h1m with rfl | h1' <;> rcases List.mem_cons.mp h2m with rfl | h2'
          · exact absurd rfl hne'
          · exact hx g₂ h2'
          · intro i' j' heq'; exact hx g₁ h1' j' i' heq'.symm
          · exact ih hM' h1' h2' hne'
      exact hpw hwf.2 hg₁ hg₂ hne i j hEq
    -- 1. Matrix factorization
    have hmat : Circuit.matrix L =
        Circuit.matrix (L.filter fun g => ¬∃ i : Fin g.arity, g.wires i ∈ S) *
        Circuit.matrix (L.filter fun g => ∃ i : Fin g.arity, g.wires i ∈ S) := by
      have haux : ∀ (M : Layer (n + q)),
          M.Pairwise (fun a b => ∀ (i : Fin a.arity) (j : Fin b.arity), a.wires i ≠ b.wires j) →
          Circuit.matrix M =
            Circuit.matrix (M.filter fun g => ¬∃ i : Fin g.arity, g.wires i ∈ S) *
            Circuit.matrix (M.filter fun g => ∃ i : Fin g.arity, g.wires i ∈ S) := by
        intro M hM; induction M with
        | nil => simp
        | cons g M ih =>
          rcases List.pairwise_cons.mp hM with ⟨hg, hM'⟩
          have hih := ih hM'
          by_cases htouch : ∃ i : Fin g.arity, g.wires i ∈ S
          · simp only [List.filter_cons, decide_eq_true htouch,
              decide_eq_false (not_not.mpr htouch), Bool.false_eq_true, ↓reduceIte,
              Circuit.matrix_cons, hih, mul_assoc]
          · simp only [List.filter_cons, decide_eq_false htouch, decide_eq_true htouch,
              Bool.false_eq_true, ↓reduceIte, Circuit.matrix_cons, hih]
            have hcomm : Circuit.matrix (M.filter fun g' => ∃ i : Fin g'.arity,
              g'.wires i ∈ S) * g.matrix =
                g.matrix * Circuit.matrix (M.filter fun g' => ∃ i : Fin g'.arity,
                  g'.wires i ∈ S) := by
              have hc : ∀ (N : Layer (n + q)), (∀ g' ∈ N, g' ∈ M) →
                  Circuit.matrix N * g.matrix = g.matrix * Circuit.matrix N := by
                intro N hN; induction N with
                | nil => simp
                | cons g' N ihN =>
                  simp only [Circuit.matrix_cons]
                  have hd : g'.matrix * g.matrix = g.matrix * g'.matrix :=
                    PlacedGate.matrix_comm_of_disjoint g' g fun i j =>
                      (hg g' (hN g' (List.mem_cons_self ..)) j i).symm
                  rw [mul_assoc, hd, ← mul_assoc,
                    ihN (fun x hx => hN x (List.mem_cons_of_mem _ hx)),
                    mul_assoc]
              exact hc _ fun g' hg' => (List.mem_filter.mp hg').1
            rw [mul_assoc, hcomm, ← mul_assoc]
      exact haux L hwf.2
    -- 2. outL disjoint from S
    have hout : ∀ g ∈ L.filter (fun g => ¬∃ i : Fin g.arity, g.wires i ∈ S),
        ∀ i : Fin g.arity, g.wires i ∉ S := by
      intro g hg i hi
      have := (List.mem_filter.mp hg).2
      simp only [decide_eq_true_eq] at this
      exact this ⟨i, hi⟩
    -- 3. S ⊆ S' and inL wires ⊆ S'
    have hfold_sub : ∀ (M : Layer (n + q)),
        S ⊆ M.foldr (fun g acc => (Finset.univ.image g.wires) ∪ acc) S ∧
        (∀ g ∈ M, ∀ i : Fin g.arity,
          g.wires i ∈ M.foldr (fun g acc => (Finset.univ.image g.wires) ∪ acc) S) := by
      intro M; induction M with
      | nil => exact ⟨subset_rfl, fun _ h => by cases h⟩
      | cons g M ih =>
        simp only [List.foldr_cons]
        refine ⟨ih.1.trans Finset.subset_union_right, fun g' hg' i => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hmem
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_right _ (ih.2 g' hmem i)
    -- 4. inL.length ≤ S.card (each gate in inL owns a distinct wire in S)
    let inL := L.filter fun g => ∃ i : Fin g.arity, g.wires i ∈ S
    have hinL_pw : inL.Pairwise
        (fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j) :=
      hwf.2.filter _
    have hinL_len : inL.length ≤ S.card := by
      let pick : Fin inL.length → Fin (n + q) := fun k =>
        have hk : ∃ i : Fin (inL[k]).arity, (inL[k]).wires i ∈ S := by
          have hmem : inL[k] ∈ inL := List.getElem_mem k.isLt
          simpa [inL] using (List.mem_filter.mp hmem).2
        (inL[k]).wires hk.choose
      have hpick_mem : ∀ k : Fin inL.length, pick k ∈ S := fun k => by
        dsimp [pick]
        exact (by simpa [inL] using (List.mem_filter.mp (List.getElem_mem k.isLt)).2 :
          ∃ i : Fin (inL[k]).arity, (inL[k]).wires i ∈ S).choose_spec
      have hpick_inj : Function.Injective pick := by
        intro k₁ k₂ hEq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hinL_pw k₁.val k₂.val k₁.isLt k₂.isLt hlt) _ _ hEq
        · exact (List.pairwise_iff_getElem.mp hinL_pw k₂.val k₁.val k₂.isLt k₁.isLt hgt) _ _
            hEq.symm
      calc inL.length = Fintype.card (Fin inL.length) := (Fintype.card_fin _).symm
        _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
        _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ => hpick_mem k)
    -- 5. S'.card ≤ S.card + inL.length ≤ 2 * S.card (each gate in inL has arity ≤ 2 and ≥ 1 wire
    -- already in S)
    have hS'_card : (inL.foldr (fun g acc => (Finset.univ.image g.wires) ∪ acc) S).card ≤
        S.card + inL.length := by
      have haux : ∀ (M : Layer (n + q)),
          (∀ g ∈ M, g.arity ≤ 2 ∧ ∃ i : Fin g.arity, g.wires i ∈ S) →
          (M.foldr (fun g acc => (Finset.univ.image g.wires) ∪ acc) S).card ≤
            S.card + M.length := by
        intro M hM; induction M with
        | nil => simp
        | cons g M ih =>
          simp only [List.foldr_cons, List.length_cons]
          rcases hM g (List.mem_cons_self ..) with ⟨hg2, ⟨i₀, hi₀⟩⟩
          let acc := M.foldr (fun g' acc => (Finset.univ.image g'.wires) ∪ acc) S
          have hi₀_acc : g.wires i₀ ∈ acc := (hfold_sub M).1 hi₀
          have hcard_union : ((Finset.univ.image g.wires) ∪ acc).card ≤ acc.card + 1 := by
            -- (image g.wires) \ acc has card ≤ g.arity - 1 ≤ 1 since g.wires i₀ ∈ image ∩ acc
            have hdiff : ((Finset.univ.image g.wires) \ acc).card ≤ 1 := by
              have hsub : (Finset.univ.image g.wires) \ acc ⊆
                  (Finset.univ.erase i₀).image g.wires := by
                intro w hw
                rcases Finset.mem_sdiff.mp hw with ⟨hwim, hwnacc⟩
                rcases Finset.mem_image.mp hwim with ⟨i, _, rfl⟩
                refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
                rintro rfl; exact hwnacc hi₀_acc
              calc ((Finset.univ.image g.wires) \ acc).card
                  ≤ ((Finset.univ.erase i₀).image g.wires).card := Finset.card_le_card hsub
                _ ≤ (Finset.univ.erase i₀).card := Finset.card_image_le
                _ = g.arity - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀),
                      Finset.card_univ, Fintype.card_fin]
                _ ≤ 1 := by omega
            have hEq : (Finset.univ.image g.wires) ∪ acc =
              ((Finset.univ.image g.wires) \ acc) ∪ acc := by
              ext w; simp
            rw [hEq]
            exact (Finset.card_union_le _ _).trans (by omega)
          have hih := ih fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')
          dsimp only [acc] at hcard_union
          omega
      exact haux inL fun g hg =>
        ⟨h2 g (List.mem_filter.mp hg).1, by simpa [inL] using (List.mem_filter.mp hg).2⟩
    refine ⟨hmat, hout, (hfold_sub inL).2, (hfold_sub inL).1, hinL_len, ?_⟩
    dsimp only [inL] at hS'_card hinL_len
    omega
  -- Inductive proof over Ls : List (Layer (n + q))
  have hrec : ∀ (Ls : List (Layer (n + q))) (S : Finset (Fin (n + q))),
      (∀ L ∈ Ls, Layer.WellFormed L) →
      (∀ L ∈ Ls, ∀ g ∈ L, ⟨g.arity, g.gate⟩ ∈ B) →
      let (lc, out, S_out) := extractLightcone Ls S
      Circuit.matrix Ls.flatten = Circuit.matrix out * Circuit.matrix lc ∧
      lc.IsOver B ∧
      (∀ g ∈ out, ∀ i : Fin g.arity, g.wires i ∉ S) ∧
      (∀ g ∈ lc, ∀ i : Fin g.arity, g.wires i ∈ S_out) ∧
      S ⊆ S_out ∧
      lc.length + S.card ≤ S.card * 2 ^ Ls.length ∧
      S_out.card ≤ S.card * 2 ^ Ls.length := by
    intro Ls S
    induction Ls generalizing S with
    | nil =>
      intro _ _
      simp [extractLightcone, Circuit.IsOver]
    | cons L Ls ih =>
      intro hwf hover
      have hLwf := hwf L (List.mem_cons_self ..)
      have hLover := hover L (List.mem_cons_self ..)
      have hL2 : ∀ g ∈ L, g.arity ≤ 2 := fun g hg => hB2 _ (hLover g hg)
      have hih := ih S (fun L' hL' => hwf L' (List.mem_cons_of_mem _ hL'))
        (fun L' hL' => hover L' (List.mem_cons_of_mem _ hL'))
      dsimp only [extractLightcone]
      rcases heq : extractLightcone Ls S with ⟨lcRest, outRest, S_mid⟩
      rw [heq] at hih
      rcases hih with ⟨hmatR, hlcR_over, houtR, hlcR_S, hS_mid, hlenR, hcardR⟩
      have hLfac := hlayer_factor L S_mid hLwf hL2
      rcases hLsp : splitLayer L S_mid with ⟨inL, outL, S_new⟩
      rw [hLsp] at hLfac
      rcases hLfac with ⟨hmatL, houtL, hinL_S, hS_new, hinL_len, hcardL⟩
      -- outL is disjoint from S_mid, and every gate in lcRest only touches S_mid, so outL commutes
      -- with lcRest!
      have hcomm : Circuit.matrix lcRest * Circuit.matrix outL =
          Circuit.matrix outL * Circuit.matrix lcRest := by
        have hc : ∀ (M₁ M₂ : Circuit (n + q)),
            (∀ g₁ ∈ M₁, ∀ g₂ ∈ M₂, ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠
              g₂.wires j) →
            Circuit.matrix M₁ * Circuit.matrix M₂ = Circuit.matrix M₂ * Circuit.matrix M₁ := by
          intro M₁ M₂ hdisj
          induction M₁ with
          | nil => simp
          | cons g₁ M₁ ih₁ =>
            simp only [Circuit.matrix_cons]
            have hg₁ : g₁.matrix * Circuit.matrix M₂ = Circuit.matrix M₂ * g₁.matrix := by
              have h2 : ∀ (N : Circuit (n + q)),
                  (∀ g₂ ∈ N, ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j) →
                  g₁.matrix * Circuit.matrix N = Circuit.matrix N * g₁.matrix := by
                intro N hN; induction N with
                | nil => simp
                | cons g₂ N ihN =>
                  simp only [Circuit.matrix_cons]
                  rw [← mul_assoc, ihN (fun x hx => hN x (List.mem_cons_of_mem _ hx)), mul_assoc,
                    PlacedGate.matrix_comm_of_disjoint g₁ g₂ (hN g₂ (List.mem_cons_self ..)),
                    ← mul_assoc]
              exact h2 M₂ fun g₂ hg₂ => hdisj g₁ (List.mem_cons_self ..) g₂ hg₂
            rw [mul_assoc, hg₁, ← mul_assoc,
              ih₁ (fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b hb),
              mul_assoc]
        exact hc lcRest outL fun g₁ hg₁ g₂ hg₂ i j hEq =>
          houtL g₂ hg₂ j (hEq ▸ hlcR_S g₁ hg₁ i)
      refine ⟨?_, ?_, ?_, ?_, hS_mid.trans hS_new, ?_, ?_⟩
      · simp only [List.flatten_cons, Circuit.matrix_append, hmatR, hmatL]
        calc Circuit.matrix outRest * Circuit.matrix lcRest *
              (Circuit.matrix outL * Circuit.matrix inL)
            = Circuit.matrix outRest * (Circuit.matrix lcRest * Circuit.matrix outL) *
                Circuit.matrix inL := by simp [mul_assoc]
          _ = Circuit.matrix outRest * (Circuit.matrix outL * Circuit.matrix lcRest) *
                Circuit.matrix inL := by rw [hcomm]
          _ = Circuit.matrix outRest * Circuit.matrix outL *
                (Circuit.matrix lcRest * Circuit.matrix inL) := by simp [mul_assoc]
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · have hmem : g ∈ L := by
            have hin_eq : inL = L.filter fun g => ∃ i : Fin g.arity, g.wires i ∈ S_mid :=
              congrArg Prod.fst hLsp.symm
            rw [hin_eq] at h; exact (List.mem_filter.mp h).1
          exact hLover g hmem
        · exact hlcR_over g h
      · intro g hg i hi
        rcases List.mem_append.mp hg with h | h
        · exact houtL g h i (hS_mid hi)
        · exact houtR g h i hi
      · intro g hg i
        rcases List.mem_append.mp hg with h | h
        · exact hinL_S g h i
        · exact hS_new (hlcR_S g h i)
      · rw [List.length_append, List.length_cons, pow_succ]
        nlinarith
      · rw [List.length_cons, pow_succ]
        nlinarith
  -- Apply hrec to C.layers with S = data qubits {0, ..., n - 1}
  let Sdata : Finset (Fin (n + q)) := Finset.univ.image (Fin.castAdd q)
  have hSdata_card : Sdata.card = n := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n q), Finset.card_univ,
      Fintype.card_fin]
  have hover : ∀ L ∈ C.layers, ∀ g ∈ L, ⟨g.arity, g.gate⟩ ∈ B := by
    intro L hL g hg
    exact hC g (List.mem_flatten.mpr ⟨L, hL, hg⟩)
  have hres := hrec C.layers Sdata C.wellFormed hover
  rcases heq : extractLightcone C.layers Sdata with ⟨lc, out, S_out⟩
  rw [heq] at hres
  rcases hres with ⟨hmat, hlc_over, hout_disj, _, _, hlen, _⟩
  refine ⟨lc, hlc_over, ?_, ?_⟩
  · rw [hSdata_card] at hlen; rw [SpacetimeCircuit.depth_eq]; omega
  · intro x
    have hout_anc : ∀ g ∈ out, ∀ i : Fin g.arity, n ≤ (g.wires i).val := by
      intro g hg i
      by_contra hlt; push Not at hlt
      apply hout_disj g hg i
      exact Finset.mem_image.mpr ⟨⟨(g.wires i).val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hev : C.eval (ketZero (n + q)) = Circuit.eval out (Circuit.eval lc (ketZero (n + q))) := by
      simp [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_eq, Circuit.eval, hmat,
        unitaryEquiv_mul]
    rw [hev, marginalProb_eval_of_ancilla_only out hout_anc]

/-- **Lemma 2.6 (`lem:LB_depth_U2CNOT`, `02quantum_computing_background.tex:190`)**:
Any layered quantum circuit over `{U(2), CNOT}` preparing an arbitrary `n`-qubit state (`n ≥ 1`)
using `q` ancilla qubits and depth at most `D` satisfies BOTH:
1. `2^n - 1 ≤ 4 * (n + q) * D` (i.e., `D ≥ Ω(2^n / (q + n))`), and
2. `2^n - 1 ≤ 4 * n * 2^D` (i.e., `D ≥ Ω(n)` unconditionally, independent of `q`). -/
theorem depth_lb_U2CNOT {n q D : ℕ} (hn : 1 ≤ n)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ C : SpacetimeCircuit (n + q),
        C.IsOver gateSetU2CNOT ∧ C.depth ≤ D ∧
        ∀ x : Fin n → Bool, marginalProb (C.eval (ketZero (n + q))) x = ‖ψ.ofLp x‖ ^ 2) :
    2 ^ n - 1 ≤ 4 * (n + q) * D ∧ 2 ^ n - 1 ≤ 4 * n * 2 ^ D := by
  have hB2 : ∀ p ∈ gateSetU2CNOT, p.1 ≤ 2 := by
    intro p hp; rcases hp with h1 | h2
    · omega
    · have := congrArg Sigma.fst h2; dsimp at this; omega
  constructor
  · have h1 : 2 ^ n - 1 ≤ 4 * ((n + q) * D) :=
      u2_gate_count_lb (U := (n + q) * D) hn fun ψ hψ => by
        rcases hprep ψ hψ with ⟨C, hC, hD, hmarg⟩
        refine ⟨q, C.toCircuit, hC, ?_, hmarg⟩
        have hu : u2GateCount C.toCircuit ≤ C.size := List.length_filter_le _ _
        exact hu.trans (C.size_le_qubits_mul_depth.trans (Nat.mul_le_mul_left _ hD))
    linarith
  · have h2 : 2 ^ n - 1 ≤ 4 * (n * 2 ^ D) :=
      u2_gate_count_lb (U := n * 2 ^ D) hn fun ψ hψ => by
        rcases hprep ψ hψ with ⟨C, hC, hD, hmarg⟩
        rcases lightcone_reduction hB2 C hC with ⟨C_lc, hlc_over, hlc_len, hlc_marg⟩
        refine ⟨q, C_lc, hlc_over, ?_, fun x => (hlc_marg x).trans (hmarg x)⟩
        have hu : u2GateCount C_lc ≤ C_lc.length := List.length_filter_le _ _
        exact hu.trans
          (hlc_len.trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) hD)))
    linarith

/-- **Lemma 2.7 (Part 1 — `Ω(n)` depth bound for arbitrary ancillas, `lem:LB_depth_discrete`)**:
Any layered quantum circuit over `{H, S, T, CNOT}` preparing an arbitrary `n`-qubit state (`n ≥ 4`)
to error `ε ∈ (0, 1/8]` with depth at most `D` (and arbitrary ancilla count `q`) must satisfy
`n ≤ 2 * D + 14` (i.e., `D ≥ Ω(n)` unconditionally). -/
theorem depth_lb_discrete_n {n D : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : SpacetimeCircuit (n + q)),
        C.IsOver gateSetHSTCNOT ∧ C.depth ≤ D ∧ PreparesApprox C.toCircuit ψ ε) :
    n ≤ 2 * D + 14 := by
  classical
  have hB2 : ∀ p ∈ gateSetHSTCNOT, p.1 ≤ 2 := by
    intro p hp; rcases hp with h | h | h | h <;>
      have := congrArg Sigma.fst h <;> dsimp at this <;> omega
  -- Lightcone reduction gives a circuit of size ≤ M := n * 2^D over {H, S, T, CNOT}
  let M : ℕ := n * 2 ^ D
  have hM_prep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : Circuit (n + q)),
        C.IsOver gateSetHSTCNOT ∧ C.length ≤ M ∧
        ∑ x : Fin n → Bool, (marginalAmp (Circuit.eval C (ketZero (n + q))) x - ‖ψ.ofLp x‖) ^ 2 ≤
          ε ^ 2 := by
    intro ψ hψ
    rcases hprep ψ hψ with ⟨q, C, hC, hD, hap⟩
    rcases lightcone_reduction hB2 C hC with ⟨C_lc, hlc_over, hlc_len, hlc_marg⟩
    refine ⟨q, C_lc, hlc_over,
      hlc_len.trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) hD)), ?_⟩
    have hamp : ∀ x, marginalAmp (Circuit.eval C_lc (ketZero (n + q))) x =
        marginalAmp (C.eval (ketZero (n + q))) x := fun x => by
      simp [marginalAmp_eq, hlc_marg x]
    simp_rw [hamp]
    exact (sum_sq_marginalAmp_sub_le _ _).trans
      (sq_le_sq' (by linarith [norm_nonneg (C.eval (ketZero (n + q)) - embedWithZeroAnc q ψ)]) hap)
  -- Re-index onto Q := n + 2 * M qubits and apply volume packing
  let Q : ℕ := n + 2 * M
  let eBit : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨eSlot, _⟩ := card_discreteSlot_le Q
  let idxToAmp (v : Fin M → Fin ((Q + 2) ^ 2)) : Fin (2 ^ n) → ℝ :=
    if h : ∀ k : Fin M, ∃ s : DiscreteSlot Q, eSlot s = v k then
      let C := discreteSlotsToCircuit (List.ofFn fun k => (h k).choose)
      fun i => marginalAmp (Circuit.eval C (ketZero Q)) (eBit i)
    else
      fun i => if i.val = 0 then 1 else 0
  let F : Finset (Fin (2 ^ n) → ℝ) := Finset.univ.image idxToAmp
  have hF_card : F.card ≤ ((Q + 2) ^ 2) ^ M := by
    calc F.card ≤ (Finset.univ : Finset (Fin M → Fin ((Q + 2) ^ 2))).card := Finset.card_image_le
      _ = ((Q + 2) ^ 2) ^ M := by simp
  have hF_unit : ∀ u ∈ F, ∑ i : Fin (2 ^ n), (u i) ^ 2 = 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
    dsimp [idxToAmp]
    split_ifs with h
    · let C := discreteSlotsToCircuit (List.ofFn fun k => (h k).choose)
      rw [Fintype.sum_equiv eBit
        (fun i => (marginalAmp (Circuit.eval C (ketZero Q)) (eBit i)) ^ 2)
        (fun x => (marginalAmp (Circuit.eval C (ketZero Q)) x) ^ 2) (fun _ => rfl),
        sum_sq_marginalAmp, LinearIsometryEquiv.norm_map, ketZero_eq, norm_ket, one_pow]
    · rw [Finset.sum_eq_single ⟨0, by positivity⟩]
      · simp
      · intro i _ hi; simp [Fin.val_ne_of_ne hi]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  have hnet : ∀ r : Fin (2 ^ n) → ℝ, (∀ i, 0 ≤ r i) → (∑ i : Fin (2 ^ n), (r i) ^ 2 = 1) →
      ∃ u ∈ F, ∑ i : Fin (2 ^ n), (u i - r i) ^ 2 ≤ ε ^ 2 := by
    intro r hr0 hr1
    let r' : (Fin n → Bool) → ℝ := fun x => r (eBit.symm x)
    have hr'0 : ∀ x, 0 ≤ r' x := fun x => hr0 _
    have hr'1 : ∑ x : Fin n → Bool, (r' x) ^ 2 = 1 := by
      rw [← Fintype.sum_equiv eBit (fun i => (r i) ^ 2) (fun x => (r' x) ^ 2)
        (fun i => by simp [r'])]
      exact hr1
    let ψ := ofNonnegReal r'
    rcases hM_prep ψ (norm_ofNonnegReal r' hr'1) with ⟨q, C, hC, hlen, hdist⟩
    rcases reindex_circuit_to_bounded_ancilla C hC hlen with ⟨C', hC', hlen', hmarg⟩
    rcases exists_discreteSlots_of_isOver_HSTCNOT C' hC' (hlen' ▸ hlen) with ⟨slots, hmat⟩
    let v : Fin M → Fin ((Q + 2) ^ 2) := fun k => eSlot (slots k)
    refine ⟨idxToAmp v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
    have hv : ∀ k : Fin M, ∃ s : DiscreteSlot Q, eSlot s = v k := fun k => ⟨slots k, rfl⟩
    have hch : (fun k : Fin M => (hv k).choose) = slots := by
      ext k; exact eSlot.injective (hv k).choose_spec
    have hamp_eq : ∀ i : Fin (2 ^ n), idxToAmp v i =
        marginalAmp (Circuit.eval C (ketZero (n + q))) (eBit i) := by
      intro i
      dsimp only [idxToAmp]
      rw [dite_eq_left hv]
      simp only [hch]
      have hev : Circuit.eval (discreteSlotsToCircuit (List.ofFn slots)) (ketZero Q) =
          Circuit.eval C' (ketZero Q) := by simp [Circuit.eval, hmat]
      rw [hev, marginalAmp_eq, marginalAmp_eq, hmarg]
    simp_rw [hamp_eq]
    have hsum_eq : ∑ i : Fin (2 ^ n),
        (marginalAmp (Circuit.eval C (ketZero (n + q))) (eBit i) - r i) ^ 2 =
        ∑ x : Fin n → Bool,
        (marginalAmp (Circuit.eval C (ketZero (n + q))) x - ‖ψ.ofLp x‖) ^ 2 := by
      rw [Fintype.sum_equiv eBit
        (fun i => (marginalAmp (Circuit.eval C (ketZero (n + q))) (eBit i) - r i) ^ 2)
        (fun x => (marginalAmp (Circuit.eval C (ketZero (n + q))) x - ‖ψ.ofLp x‖) ^ 2)
        (fun i => by rw [norm_ofNonnegReal_apply hr'0]; simp [r'])]
    rw [hsum_eq]; exact hdist
  have hpack := card_ge_of_eps_net_nonneg_sphere (N := 2 ^ n) Nat.one_le_two_pow hε0 (by linarith)
    F hF_unit hnet
  -- Since 4ε ≤ 1/2, 2^{2^n - 4} ≤ F.card ≤ ((Q + 2)^2)^M
  have hpow2 : (4 * ε) ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ n - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hcard_lb : 2 ^ (2 ^ n - 4) ≤ F.card := by
    have h1 : (1 : ℝ) ≤ 8 * (F.card : ℝ) * (1 / 2 : ℝ) ^ (2 ^ n - 1) :=
      hpack.trans (by gcongr)
    have h2 : (2 : ℝ) ^ (2 ^ n - 4) ≤ (F.card : ℝ) := by
      have hge4 : 4 ≤ 2 ^ n := by
        calc 4 ≤ 2 ^ 4 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have hsub : 2 ^ n - 1 = (2 ^ n - 4) + 3 := by omega
      rw [hsub, pow_add, one_div, inv_pow, inv_pow] at h1
      have h23 : (2 : ℝ) ^ 3 = 8 := by norm_num
      rw [h23] at h1
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n - 4) := by positivity
      have h3 : (1 : ℝ) ≤ (F.card : ℝ) * ((2 : ℝ) ^ (2 ^ n - 4))⁻¹ := by linarith
      have := mul_le_mul_of_nonneg_right h3 hpos.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    exact_mod_cast h2
  -- Show by contradiction that n > 2*D + 14 is impossible
  by_contra hgt; push Not at hgt
  -- Bound Q + 2 ≤ 4 * M ≤ 2^(D + n + 2) and hence ((Q+2)^2)^M < 2^(2^n - 4)
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have : 1 ≤ n := by omega
    exact Nat.mul_pos this (Nat.pos_of_ne_zero (by positivity))
  have hQ2_le : Q + 2 ≤ 5 * M := by
    have : n ≤ M := Nat.le_mul_of_pos_right n (by positivity)
    omega
  have h5M_le : 5 * M ≤ 2 ^ (D + n) := by
    -- 5 * n ≤ 2 ^ n for n ≥ 5 (and since n > 2*D + 14 ≥ 14, n ≥ 15!)
    have hn15 : 15 ≤ n := by omega
    have h5n : 5 * n ≤ 2 ^ n := by
      have haux : ∀ k : ℕ, 5 ≤ k → 5 * k ≤ 2 ^ k := by
        intro k hk; induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ]; omega
      exact haux n (by omega)
    calc 5 * M = (5 * n) * 2 ^ D := by simp [M]; ring
      _ ≤ 2 ^ n * 2 ^ D := Nat.mul_le_mul_right _ h5n
      _ = 2 ^ (D + n) := by rw [← pow_add, add_comm]
  have hcard_ub : F.card ≤ 2 ^ (2 * (D + n) * M) := by
    calc F.card ≤ ((Q + 2) ^ 2) ^ M := hF_card
      _ ≤ ((5 * M) ^ 2) ^ M := Nat.pow_le_pow_left (Nat.pow_le_pow_left hQ2_le 2) M
      _ ≤ ((2 ^ (D + n)) ^ 2) ^ M := Nat.pow_le_pow_left (Nat.pow_le_pow_left h5M_le 2) M
      _ = 2 ^ (2 * (D + n) * M) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hexp_le : 2 ^ n - 4 ≤ 2 * (D + n) * M :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hcard_lb.trans hcard_ub)
  -- Yet 2 * (D + n) * n * 2^D < 2^n - 4 when n ≥ 2*D + 15!
  have hn15 : 15 ≤ n := by omega
  have h2Dn : 2 * (D + n) * n ≤ 3 * n * n := by nlinarith
  have h3n2_lt : 3 * n * n * 2 ^ D + 4 < 2 ^ n := by
    -- Since D ≤ (n - 15) / 2, we have 2 * D + 15 ≤ n, so 2^D * 2^15 ≤ 2^n / 2^D...
    -- Even simpler: prove 3 * k * k < 2 ^ (k - (k - 15)/2) - 4, or prove directly:
    -- 3 * n * n + 4 ≤ 2 ^ (n - D) since n - D ≥ (n + 15) / 2 ≥ 15 and 3 * k * k < 2^((k+15)/2) for
    -- k ≥ 15!
    have hgap : (n + 15) / 2 ≤ n - D := by omega
    have hpoly_t : ∀ t : ℕ, 15 ≤ t → 12 * t * t + 4 < 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]; nlinarith
    have hstep1 : 3 * n * n + 4 < 2 ^ (n - D) := by
      set t := (n + 15) / 2
      have ht15 : 15 ≤ t := by omega
      have hn_le_2t : n ≤ 2 * t := by omega
      have h1 : 3 * n * n + 4 ≤ 12 * t * t + 4 := by nlinarith
      exact (h1.trans_lt (hpoly_t t ht15)).trans_le (Nat.pow_le_pow_right (by norm_num) hgap)
    have hDle : D ≤ n := by omega
    calc 3 * n * n * 2 ^ D + 4
        ≤ (3 * n * n + 4) * 2 ^ D := by
          have : 1 ≤ 2 ^ D := Nat.one_le_two_pow; nlinarith
      _ < 2 ^ (n - D) * 2 ^ D := Nat.mul_lt_mul_of_pos_right hstep1 (by positivity)
      _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hDle]
  have hbad : 2 * (D + n) * M + 4 < 2 ^ n := by
    calc 2 * (D + n) * M + 4 = (2 * (D + n) * n) * 2 ^ D + 4 := by simp [M]; ring
      _ ≤ 3 * n * n * 2 ^ D + 4 := by gcongr
      _ < 2 ^ n := h3n2_lt
  omega

/-- **Lemma 2.7 (Part 2 — Bounded-degree architecture, `lem:LB_depth_discrete`)**:
If every `n`-qubit unit state (`n ≥ 4`) can be prepared to error `ε ∈ (0, 1/16]` by a depth-`D`
layered circuit over `{H, S, T, CNOT}` using `q ≤ c * 2^n` ancillas on an interaction graph of
maximum degree `Δ ≥ 1`, then:
1. `n ≤ 2 * D + 14`, AND
2. `D ≥ Ω(log(1/ε) / ((c + 1) * log(4 + Δ)))`, hence `D = Ω(n + log(1/ε))` for constant `c, Δ`. -/
theorem depth_lb_discrete_bounded_degree {n q D c Δ : ℕ} {ε : ℝ}
    (hn : 4 ≤ n) (hΔ : 1 ≤ Δ) (hq : q ≤ c * 2 ^ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (adj : Fin (n + q) → Finset (Fin (n + q)))
    (hdeg : ∀ u, (adj u).card ≤ Δ)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ C : SpacetimeCircuit (n + q),
        C.IsOver gateSetHSTCNOT ∧ C.depth ≤ D ∧ PreparesApprox C.toCircuit ψ ε ∧
        ∀ L ∈ C.layers, ∀ g ∈ L, ∀ h2 : g.arity = 2,
          g.wires ⟨1, by omega⟩ ∈ adj (g.wires ⟨0, by omega⟩)) :
    n ≤ 2 * D + 14 ∧
    (Real.log (1 / ε) / (8 * ((c + 1 : ℕ) : ℝ) * Real.log ((4 + Δ : ℕ) : ℝ))) ≤ (D : ℝ) := by
  classical
  refine ⟨depth_lb_discrete_n hn hε0 (by linarith) fun ψ hψ => by
      rcases hprep ψ hψ with ⟨C, hC, hD, hap, _⟩
      exact ⟨q, C, hC, hD, hap⟩, ?_⟩
  let Q : ℕ := n + q
  -- Encode each well-formed layer on bounded-degree graph by assigning each qubit u a code in Fin
  -- (4 + Δ):
  -- 0 = idle (or target of CNOT), 1 = H, 2 = S, 3 = T, 4 + idx = CNOT control to the idx-th
  -- neighbor in adj u
  let adjList (u : Fin Q) : List (Fin Q) := (adj u).toList
  let codeToLayer (f : Fin Q → Fin (4 + Δ)) : Layer Q :=
    (List.finRange Q).filterMap fun u =>
      let v := (f u).val
      if v = 1 then some (place1 Gate.hadamard u)
      else if v = 2 then some (place1 gateS u)
      else if v = 3 then some (place1 Gate.phaseT u)
      else if h4 : 4 ≤ v then
        if hlt : v - 4 < (adjList u).length then
          let b := (adjList u)[v - 4]
          if hne : u ≠ b then some (place2 Gate.cnot u b hne) else none
        else none
      else none
  -- Every valid bounded-degree well-formed layer over {H, S, T, CNOT} has the same matrix as
  -- codeToLayer f
  -- (since gates in a well-formed layer have pairwise disjoint wires, they commute pairwise, so
  -- reordering
  -- them by ascending control/single wire preserves Circuit.matrix!).
  have hlayer_code : ∀ (L : Layer Q), Layer.WellFormed L →
      (∀ g ∈ L, ⟨g.arity, g.gate⟩ ∈ gateSetHSTCNOT) →
      (∀ g ∈ L, ∀ h2 : g.arity = 2, g.wires ⟨1, by omega⟩ ∈ adj (g.wires ⟨0, by omega⟩)) →
      ∃ f : Fin Q → Fin (4 + Δ),
        Circuit.matrix (codeToLayer f) = Circuit.matrix L := by
    intro L hwf hover hadj
    -- For each qubit u, there is at most one gate in L whose wire 0 is u
    have huniq : ∀ u : Fin Q, ∀ g₁, ∀ hg₁ : g₁ ∈ L, ∀ g₂, ∀ hg₂ : g₂ ∈ L,
        g₁.wires ⟨0, hwf.1 g₁ hg₁⟩ = u → g₂.wires ⟨0, hwf.1 g₂ hg₂⟩ = u → g₁ = g₂ := by
      intro u g₁ hg₁ g₂ hg₂ h1 h2
      by_contra hne
      have hpw : ∀ {M : Layer Q},
          M.Pairwise (fun a b => ∀ (i : Fin a.arity) (j : Fin b.arity), a.wires i ≠ b.wires j) →
          g₁ ∈ M → g₂ ∈ M → g₁ ≠ g₂ →
          ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := by
        intro M hM; induction M with
        | nil => intro h; cases h
        | cons x M ih =>
          intro h1m h2m hne'
          rcases List.pairwise_cons.mp hM with ⟨hx, hM'⟩
          rcases List.mem_cons.mp h1m with rfl | h1' <;> rcases List.mem_cons.mp h2m with rfl | h2'
          · exact absurd rfl hne'
          · exact hx g₂ h2'
          · intro i' j' heq'; exact hx g₁ h1' j' i' heq'.symm
          · exact ih hM' h1' h2' hne'
      exact hpw hwf.2 hg₁ hg₂ hne ⟨0, hwf.1 g₁ hg₁⟩ ⟨0, hwf.1 g₂ hg₂⟩ (h1.trans h2.symm)
    -- Choose f u by checking if any g ∈ L has wire 0 = u
    have hf_ex : ∀ u : Fin Q, ∃ c : Fin (4 + Δ),
        (let v := c.val
         if v = 1 then some (place1 Gate.hadamard u)
         else if v = 2 then some (place1 gateS u)
         else if v = 3 then some (place1 Gate.phaseT u)
         else if h4 : 4 ≤ v then
           if hlt : v - 4 < (adjList u).length then
             let b := (adjList u)[v - 4]
             if hne : u ≠ b then some (place2 Gate.cnot u b hne) else none
           else none
         else none) =
        (if h : ∃ g, ∃ hg : g ∈ L, g.wires ⟨0, hwf.1 g hg⟩ = u then
          let g := h.choose
          some g
        else none) := by
      intro u
      by_cases h : ∃ g, ∃ hg : g ∈ L, g.wires ⟨0, hwf.1 g hg⟩ = u
      · rw [dite_eq_left h]
        set g := h.choose
        have hg_mem : g ∈ L := h.choose_spec.1
        have hg_w0 : g.wires ⟨0, hwf.1 g hg_mem⟩ = u := h.choose_spec.2
        have hgo := hover g hg_mem
        rcases g with ⟨arity, gate, wires⟩
        simp only [mem_gateSetHSTCNOT_iff] at hgo
        rcases hgo with hH | hS | hT | hCN
        · cases hH
          have hw : wires = wire1 u := by ext i; fin_cases i; exact congrArg Fin.val hg_w0
          refine ⟨⟨1, by omega⟩, ?_⟩
          simp [place1_eq, hw]
        · cases hS
          have hw : wires = wire1 u := by ext i; fin_cases i; exact congrArg Fin.val hg_w0
          refine ⟨⟨2, by omega⟩, ?_⟩
          simp [place1_eq, hw]
        · cases hT
          have hw : wires = wire1 u := by ext i; fin_cases i; exact congrArg Fin.val hg_w0
          refine ⟨⟨3, by omega⟩, ?_⟩
          simp [place1_eq, hw]
        · cases hCN
          let b := wires ⟨1, by omega⟩
          have hub : u ≠ b := fun heq => by
            have := wires.injective (hg_w0.trans heq)
            simp at this
          have hw : wires = wire2 u b hub := by
            ext i; fin_cases i
            · exact congrArg Fin.val hg_w0
            · rfl
          have hb_adj : b ∈ adj u := by
            have h1 := hadj ⟨2, Gate.cnot, wires⟩ hg_mem rfl
            dsimp only at h1 hg_w0
            rw [hg_w0] at h1
            exact h1
          have hb_list : b ∈ adjList u := Finset.mem_toList.mpr hb_adj
          rcases List.getElem_of_mem hb_list with ⟨idx, hidx_lt, hidx_eq⟩
          have hlen_le : (adjList u).length ≤ Δ := by
            rw [Finset.length_toList]; exact hdeg u
          refine ⟨⟨4 + idx, by omega⟩, ?_⟩
          have hne1 : ¬ (4 + idx = 1) := by omega
          have hne2 : ¬ (4 + idx = 2) := by omega
          have hne3 : ¬ (4 + idx = 3) := by omega
          have hge4 : 4 ≤ 4 + idx := by omega
          have hsub : 4 + idx - 4 = idx := by omega
          simp only [hne1, hne2, hne3, ↓reduceIte, hge4, ↓reduceDIte, hsub, hidx_lt, hidx_eq]
          rw [dite_eq_left hub]
          congr 1; simp [place2_eq, hw]
      · rw [dite_eq_right h]
        refine ⟨⟨0, by omega⟩, by simp⟩
    choose f hf using hf_ex
    refine ⟨f, ?_⟩
    -- Now codeToLayer f is a permutation of L (with pairwise disjoint gates), hence has the same
    -- matrix!
    have hperm : (codeToLayer f).Perm L := by
      have hnd_L : L.Nodup := by
        have haux : ∀ (M : Layer Q), Layer.WellFormed M → M.Nodup := by
          intro M hM; induction M with
          | nil => exact List.nodup_nil
          | cons g M ih =>
            rcases List.pairwise_cons.mp hM.2 with ⟨hg, hM'⟩
            refine List.nodup_cons.mpr ⟨fun hmem => ?_,
              ih ⟨fun g' hg' => hM.1 g' (List.mem_cons_of_mem _ hg'), hM'⟩⟩
            have h0 : 1 ≤ g.arity := hM.1 g (List.mem_cons_self ..)
            exact hg g hmem ⟨0, h0⟩ ⟨0, h0⟩ rfl
        exact haux L hwf
      let optG (u : Fin Q) : Option (PlacedGate Q) :=
        if h : ∃ g, ∃ hg : g ∈ L, g.wires ⟨0, hwf.1 g hg⟩ = u then some h.choose else none
      have hcode_eq : codeToLayer f = (List.finRange Q).filterMap optG := by
        dsimp only [codeToLayer]
        congr 1; funext u; exact hf u
      have hnd_code : (codeToLayer f).Nodup := by
        rw [hcode_eq]
        refine (List.nodup_finRange Q).filterMap fun u₁ u₂ g h1 h2 => ?_
        dsimp only [optG] at h1 h2
        split_ifs at h1 with hex1
        · split_ifs at h2 with hex2
          · have hg1 : hex1.choose = g := Option.some.inj h1
            have hg2 : hex2.choose = g := Option.some.inj h2
            have hw1 := hex1.choose_spec.2
            have hw2 := hex2.choose_spec.2
            have hu1 : g.wires ⟨0, hwf.1 g (hg1 ▸ hex1.choose_spec.1)⟩ = u₁ := by
              generalize_proofs hp1; revert hp1; rw [← hg1]; intro hp1; exact hw1
            have hu2 : g.wires ⟨0, hwf.1 g (hg2 ▸ hex2.choose_spec.1)⟩ = u₂ := by
              generalize_proofs hp2; revert hp2; rw [← hg2]; intro hp2; exact hw2
            rw [← hu1, ← hu2]
          · cases h2
        · cases h1
      refine (List.perm_ext_iff_of_nodup hnd_code hnd_L).mpr fun g => ?_
      rw [hcode_eq, List.mem_filterMap]
      constructor
      · rintro ⟨u, _, hu⟩
        dsimp only [optG] at hu
        split_ifs at hu with hex
        · rw [← Option.some.inj hu]; exact hex.choose_spec.1
      · intro hg
        let u := g.wires ⟨0, hwf.1 g hg⟩
        refine ⟨u, List.mem_finRange u, ?_⟩
        have hex : ∃ g', ∃ hg' : g' ∈ L, g'.wires ⟨0, hwf.1 g' hg'⟩ = u := ⟨g, hg, rfl⟩
        dsimp only [optG]
        rw [dite_eq_left hex]
        congr 1
        exact huniq u hex.choose hex.choose_spec.1 g hg hex.choose_spec.2 rfl
    -- Any two permutations of a list of pairwise disjoint gates have equal Circuit.matrix
    have hmat_perm : ∀ {M₁ M₂ : Layer Q},
        M₁.Pairwise (fun a b => ∀ (i : Fin a.arity) (j : Fin b.arity), a.wires i ≠ b.wires j) →
        M₁.Perm M₂ → Circuit.matrix M₁ = Circuit.matrix M₂ := by
      intro M₁ M₂ hpw hp
      induction hp with
      | nil => rfl
      | cons g hp ih =>
        simp only [Circuit.matrix_cons]
        rw [ih (List.pairwise_cons.mp hpw).2]
      | swap g₁ g₂ M =>
        rcases List.pairwise_cons.mp hpw with ⟨h1, _⟩
        have hd : g₂.matrix * g₁.matrix = g₁.matrix * g₂.matrix :=
          PlacedGate.matrix_comm_of_disjoint g₂ g₁ (h1 g₁ (List.mem_cons_self ..))
        simp only [Circuit.matrix_cons, mul_assoc, hd]
      | trans hp₁ hp₂ ih₁ ih₂ =>
        have hpw₂ := (hp₁.pairwise_iff (fun {a b} h i j => (h j i).symm)).mp hpw
        exact (ih₁ hpw).trans (ih₂ hpw₂)
    exact (hmat_perm hwf.2 hperm.symm).symm
  -- Pad to exactly D layers: at most (4 + Δ)^(D * Q) circuits
  let eBit : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  let codeToAmp (codes : Fin D → Fin Q → Fin (4 + Δ)) : Fin (2 ^ n) → ℝ :=
    let C : Circuit Q := (List.ofFn fun t => codeToLayer (codes t)).flatten
    fun i => marginalAmp (Circuit.eval C (ketZero Q)) (eBit i)
  let F : Finset (Fin (2 ^ n) → ℝ) := Finset.univ.image codeToAmp
  have hF_card : F.card ≤ (4 + Δ) ^ (D * Q) := by
    calc F.card ≤ (Finset.univ : Finset (Fin D → Fin Q → Fin (4 + Δ))).card := Finset.card_image_le
      _ = ((4 + Δ) ^ Q) ^ D := by simp
      _ = (4 + Δ) ^ (D * Q) := by rw [← pow_mul, mul_comm]
  have hF_unit : ∀ u ∈ F, ∑ i : Fin (2 ^ n), (u i) ^ 2 = 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨codes, _, rfl⟩
    dsimp [codeToAmp]
    let C : Circuit Q := (List.ofFn fun t => codeToLayer (codes t)).flatten
    rw [Fintype.sum_equiv eBit
      (fun i => (marginalAmp (Circuit.eval C (ketZero Q)) (eBit i)) ^ 2)
      (fun x => (marginalAmp (Circuit.eval C (ketZero Q)) x) ^ 2) (fun _ => rfl),
      sum_sq_marginalAmp, LinearIsometryEquiv.norm_map, ketZero_eq, norm_ket, one_pow]
  have hnet : ∀ r : Fin (2 ^ n) → ℝ, (∀ i, 0 ≤ r i) → (∑ i : Fin (2 ^ n), (r i) ^ 2 = 1) →
      ∃ u ∈ F, ∑ i : Fin (2 ^ n), (u i - r i) ^ 2 ≤ ε ^ 2 := by
    intro r hr0 hr1
    let r' : (Fin n → Bool) → ℝ := fun x => r (eBit.symm x)
    have hr'0 : ∀ x, 0 ≤ r' x := fun x => hr0 _
    have hr'1 : ∑ x : Fin n → Bool, (r' x) ^ 2 = 1 := by
      rw [← Fintype.sum_equiv eBit (fun i => (r i) ^ 2) (fun x => (r' x) ^ 2)
        (fun i => by simp [r'])]
      exact hr1
    let ψ := ofNonnegReal r'
    rcases hprep ψ (norm_ofNonnegReal r' hr'1) with ⟨C, hC, hD, hap, hadj⟩
    have hlayer_ex : ∀ t : Fin D, ∃ f : Fin Q → Fin (4 + Δ),
        Circuit.matrix (codeToLayer f) =
        if h : t.val < C.layers.length then Circuit.matrix C.layers[t.val] else 1 := by
      intro t
      by_cases h : t.val < C.layers.length
      · rw [dite_eq_left h]
        have hmem := List.getElem_mem h
        exact hlayer_code C.layers[t.val] (C.wellFormed _ hmem)
          (fun g hg => hC g (List.mem_flatten.mpr ⟨_, hmem, hg⟩)) (hadj _ hmem)
      · rw [dite_eq_right h]
        refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
        have : codeToLayer (fun _ => ⟨0, by omega⟩) = [] := by
          simp [codeToLayer]
        rw [this]; rfl
    choose codes hcodes using hlayer_ex
    -- Show matrix of flattened codeToLayer equals matrix of C.toCircuit
    have hmat_eq : Circuit.matrix ((List.ofFn fun t => codeToLayer (codes t)).flatten) =
        Circuit.matrix C.toCircuit := by
      have haux : ∀ (k : ℕ) (hk : k ≤ D),
          Circuit.matrix ((List.ofFn fun t : Fin k => codeToLayer (codes ⟨t.val,
            by omega⟩)).flatten) =
          Circuit.matrix (C.layers.take k).flatten := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          have hofFn : (List.ofFn fun t : Fin (k + 1) => codeToLayer (codes ⟨t.val, by omega⟩)) =
              (List.ofFn fun t : Fin k => codeToLayer (codes ⟨t.val, by omega⟩)) ++
              [codeToLayer (codes ⟨k, hk⟩)] := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn,
              List.getElem_singleton]
            split_ifs with hlt
            · rfl
            · have hik : i = k := by simp only [List.length_ofFn] at hi1; omega
              subst hik; rfl
          rw [hofFn, List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil, Circuit.matrix_append]
          rw [ih (by omega), hcodes ⟨k, hk⟩]
          by_cases hlt : k < C.layers.length
          · rw [dite_eq_left hlt, List.take_succ_eq_append_getElem hlt, List.flatten_append,
              List.flatten_cons, List.flatten_nil, List.append_nil, Circuit.matrix_append]
          · rw [dite_eq_right hlt, one_mul, List.take_of_length_le (by omega : C.layers.length ≤
            k + 1),
              List.take_of_length_le (by omega : C.layers.length ≤ k)]
      have hD' := haux D le_rfl
      rwa [List.take_of_length_le hD] at hD'
    refine ⟨codeToAmp codes, Finset.mem_image.mpr ⟨codes, Finset.mem_univ _, rfl⟩, ?_⟩
    have hev : Circuit.eval ((List.ofFn fun t => codeToLayer (codes t)).flatten) (ketZero Q) =
        Circuit.eval C.toCircuit (ketZero Q) := by simp [Circuit.eval, hmat_eq]
    have hsum_eq : ∑ i : Fin (2 ^ n), (codeToAmp codes i - r i) ^ 2 =
        ∑ x : Fin n → Bool,
        (marginalAmp (Circuit.eval C.toCircuit (ketZero Q)) x - ‖ψ.ofLp x‖) ^ 2 := by
      rw [Fintype.sum_equiv eBit
        (fun i => (codeToAmp codes i - r i) ^ 2)
        (fun x => (marginalAmp (Circuit.eval C.toCircuit (ketZero Q)) x - ‖ψ.ofLp x‖) ^ 2)
        (fun i => by dsimp only [codeToAmp]; rw [hev, norm_ofNonnegReal_apply hr'0]; simp [r'])]
    rw [hsum_eq]
    exact (sum_sq_marginalAmp_sub_le _ _).trans
      (sq_le_sq' (by linarith [norm_nonneg (Circuit.eval C.toCircuit (ketZero Q) -
        embedWithZeroAnc q ψ)]) hap)
  have hpack := card_ge_of_eps_net_nonneg_sphere (N := 2 ^ n) Nat.one_le_two_pow hε0 (by linarith)
    F hF_unit hnet
  -- Take logs: (D * Q) * log(4 + Δ) ≥ (2^n - 1) * log(1/(4ε)) - log 8 ≥ 2^n * log(1/ε) / 8
  have hQ_le : Q ≤ (c + 1) * 2 ^ n := by
    have hn_le : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have : n + q ≤ 2 ^ n + c * 2 ^ n := Nat.add_le_add hn_le hq
    dsimp only [Q]; linarith
  have hprod : 1 ≤ 8 * ((4 + Δ : ℝ) ^ (D * Q)) * (4 * ε) ^ (2 ^ n - 1) := by
    calc 1 ≤ 8 * (F.card : ℝ) * (4 * ε) ^ (2 ^ n - 1) := hpack
      _ ≤ 8 * ((4 + Δ : ℝ) ^ (D * Q)) * (4 * ε) ^ (2 ^ n - 1) := by
          gcongr; exact_mod_cast hF_card
  have hlog : (2 ^ n - 1 : ℝ) * Real.log (1 / (4 * ε)) - Real.log 8 ≤
      (D : ℝ) * (Q : ℝ) * Real.log ((4 + Δ : ℕ) : ℝ) := by
    have h4Δ : (0 : ℝ) < ((4 + Δ : ℕ) : ℝ) := by positivity
    have h0 : (0 : ℝ) ≤ Real.log (8 * ((4 + Δ : ℝ) ^ (D * Q)) * (4 * ε) ^ (2 ^ n - 1)) := by
      rw [← Real.log_one]; exact Real.log_le_log (by norm_num) hprod
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h0
    have hinv : Real.log (1 / (4 * ε)) = -Real.log (4 * ε) := by rw [one_div, Real.log_inv]
    have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ n), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at h0; rw [hinv]; push_cast at h0 ⊢; linarith
  -- Simplify lower bound on LHS ≥ (2^n) * log(1/ε) / 8
  have h1ε_ge16 : 16 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog_ge : Real.log (1 / (4 * ε)) ≥ (1 / 2) * Real.log (1 / ε) := by
    have hsq : (1 / ε) ≤ (1 / (4 * ε)) ^ 2 := by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      calc (1 / ε) * (4 * ε) ^ 2 = 16 * ε := by field_simp [hε0.ne']; ring
        _ ≤ 1 := by linarith
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hlog1ε_ge : (2 : ℝ) ≤ Real.log (1 / ε) := by
    have hexp : Real.exp 2 < 16 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ < 3 * 3 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
        _ < 16 := by norm_num
    have := Real.log_le_log (Real.exp_pos 2) (hexp.le.trans h1ε_ge16)
    rwa [Real.log_exp] at this
  have hlog8_le : Real.log 8 ≤ 3 := by
    have hlt : (8 : ℝ) ≤ Real.exp 3 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.log_le_log (by norm_num) hlt; rwa [Real.log_exp] at this
  have h2n_ge16 : (16 : ℝ) ≤ (2 ^ n : ℝ) := by
    have : 16 ≤ 2 ^ n := calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have hlhs : (2 ^ n : ℝ) * Real.log (1 / ε) / 8 ≤
      (2 ^ n - 1 : ℝ) * Real.log (1 / (4 * ε)) - Real.log 8 := by
    have h2n1 : (2 ^ n - 1 : ℝ) ≥ (15 / 16) * (2 ^ n : ℝ) := by linarith
    have ht1 : (2 ^ n - 1 : ℝ) * Real.log (1 / (4 * ε)) ≥
        (15 / 32) * ((2 ^ n : ℝ) * Real.log (1 / ε)) := by
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 / ε)]
    have ht2 : Real.log 8 ≤ (3 / 32) * ((2 ^ n : ℝ) * Real.log (1 / ε)) := by nlinarith
    have hX : 0 ≤ (2 ^ n : ℝ) * Real.log (1 / ε) := by positivity
    linarith
  have hlogΔ_pos : 0 < Real.log ((4 + Δ : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 4 + Δ))
  have hQ_real : (Q : ℝ) ≤ ((c + 1 : ℕ) : ℝ) * (2 ^ n : ℝ) := by exact_mod_cast hQ_le
  have hrhs : (D : ℝ) * (Q : ℝ) * Real.log ((4 + Δ : ℕ) : ℝ) ≤
      (D : ℝ) * (((c + 1 : ℕ) : ℝ) * (2 ^ n : ℝ)) * Real.log ((4 + Δ : ℕ) : ℝ) := by
    gcongr
  have hcomb : (2 ^ n : ℝ) * Real.log (1 / ε) / 8 ≤
      (D : ℝ) * (((c + 1 : ℕ) : ℝ) * (2 ^ n : ℝ)) * Real.log ((4 + Δ : ℕ) : ℝ) :=
    hlhs.trans (hlog.trans hrhs)
  rw [div_le_iff₀ (by positivity)]
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  nlinarith

/-- **Lemma 2.7 (Part 3 — All-to-all depth bound via size lower bound, `lem:LB_depth_discrete`)**:
For unrestricted all-to-all connectivity with `q ≤ c * 2^n` ancillas (`n ≥ 4`, `0 < ε ≤ 1/16`),
depth `D` satisfies BOTH `n ≤ 2 * D + 14` AND
`D ≥ log(1/ε) / (48 * (c + 1) * (n + log(log(1/ε)) + 4))`. -/
theorem depth_lb_discrete_all_to_all {n q D c : ℕ} {ε : ℝ}
    (hn : 4 ≤ n) (hq : q ≤ c * 2 ^ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ C : SpacetimeCircuit (n + q),
        C.IsOver gateSetHSTCNOT ∧ C.depth ≤ D ∧ PreparesApprox C.toCircuit ψ ε) :
    n ≤ 2 * D + 14 ∧
    Real.log (1 / ε) / (48 * ((c + 1 : ℕ) : ℝ) * ((n : ℝ) + Real.log (Real.log (1 / ε)) + 4)) ≤
      (D : ℝ) := by
  refine ⟨depth_lb_discrete_n hn hε0 (by linarith) fun ψ hψ => by
      rcases hprep ψ hψ with ⟨C, hC, hD, hap⟩
      exact ⟨q, C, hC, hD, hap⟩, ?_⟩
  have hsize := (size_lb_HSTCNOT (n := n) (M := (n + q) * D) (by omega) hε0 hε1 fun ψ hψ => by
    rcases hprep ψ hψ with ⟨C, hC, hD, hap⟩
    exact ⟨q, C.toCircuit, hC, C.size_le_qubits_mul_depth.trans (Nat.mul_le_mul_left _ hD), hap⟩).2
  have hQ_le : n + q ≤ (c + 1) * 2 ^ n := by
    have hn_le : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    linarith
  have hQ_real : ((n + q : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) * (2 ^ n : ℝ) := by exact_mod_cast hQ_le
  have h1ε_ge16 : 16 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog1ε_ge : (2 : ℝ) ≤ Real.log (1 / ε) := by
    have hexp : Real.exp 2 < 16 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ < 3 * 3 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
        _ < 16 := by norm_num
    have := Real.log_le_log (Real.exp_pos 2) (hexp.le.trans h1ε_ge16)
    rwa [Real.log_exp] at this
  have hden_pos : 0 < (n : ℝ) + Real.log (Real.log (1 / ε)) + 4 := by
    have : 0 ≤ Real.log (Real.log (1 / ε)) := Real.log_nonneg (by linarith)
    positivity
  have hstep : (2 ^ n : ℝ) * Real.log (1 / ε) /
      (48 * ((n : ℝ) + Real.log (Real.log (1 / ε)) + 4)) ≤
      ((c + 1 : ℕ) : ℝ) * (2 ^ n : ℝ) * (D : ℝ) := by
    calc _ ≤ (((n + q) * D : ℕ) : ℝ) := hsize
      _ = ((n + q : ℕ) : ℝ) * (D : ℝ) := by push_cast; ring
      _ ≤ ((c + 1 : ℕ) : ℝ) * (2 ^ n : ℝ) * (D : ℝ) := by gcongr
  rw [div_le_iff₀ (by positivity)]
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have := (div_le_iff₀ (by positivity : 0 < 48 * ((n : ℝ) + Real.log (Real.log (1 / ε)) +
    4))).mp hstep
  nlinarith

end Papers.arxiv_2303_02131
