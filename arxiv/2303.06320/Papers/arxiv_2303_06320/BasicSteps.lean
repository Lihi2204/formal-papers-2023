module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.ExchangeAxioms
public import Papers.arxiv_2303_06320.TangentCone

/-!
# Basic Step Criteria, `cone(Φ_B(p))`, and Step Cancellation

Formalization of the basic feasible-step characterizations and step cancellation lemmas from Yuni
Iwamasa, *Characterizations of the set of integer points in an integral bisubmodular polyhedron*
(`arXiv:2303.06320v1`, Section 3.2):

1. **Single- and two-coordinate step criteria**:
   `basic_single_mem_feasibleStepSet_tfae` and `basic_pair_mem_feasibleStepSet_tfae` characterizing
   `± χ_u ∈ Φ_B(p)` and `s_u + s_v ∈ Φ_B(p)` via `depSign`, together with the `Fin 2` counterexample
   `lemBasic_printed_witness_fin2` for the printed `s_v ∈ {± χ_u}` condition on line 621.
2. **Tangent cone generation**: `cone_feasibleStepSet_eq_polyTangentCone` proving that
   `cone(Φ_B(p))` coincides with the tangent cone of `P(f)` at `p ∈ B = P(f) ∩ ℤ^V`.
3. **Cancellation closure**: `mem_feasibleStepSet_of_add_neg_single` and
   `pair_or_singles_mem_feasibleStepSet_of_cancel`.

## Main declarations

- `Papers.arxiv_2303_06320.basic_single_mem_feasibleStepSet_tfae`,
  `Papers.arxiv_2303_06320.basic_pair_mem_feasibleStepSet_tfae`.
- `Papers.arxiv_2303_06320.lemBasic_printed_witness_fin2`.
- `Papers.arxiv_2303_06320.cone_feasibleStepSet_eq_polyTangentCone`.
- `Papers.arxiv_2303_06320.mem_feasibleStepSet_of_add_neg_single`,
  `Papers.arxiv_2303_06320.pair_or_singles_mem_feasibleStepSet_of_cancel`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 3.2 (`\label{lem:basic}`, lines 612–628):
  `Papers.arxiv_2303_06320.basic_single_mem_feasibleStepSet_tfae`,
  `Papers.arxiv_2303_06320.basic_pair_mem_feasibleStepSet_tfae`.
- `arXiv:2303.06320v1`, Section 3.2 (lines 632–649):
  `Papers.arxiv_2303_06320.cone_feasibleStepSet_eq_polyTangentCone`.
- `arXiv:2303.06320v1`, Section 3.2 (`\label{lem:sum}`, lines 656–685):
  `Papers.arxiv_2303_06320.mem_feasibleStepSet_of_add_neg_single`,
  `Papers.arxiv_2303_06320.pair_or_singles_mem_feasibleStepSet_of_cancel`.

## Formalization notes

- In `arXiv:2303.06320v1`, Section 3.2 (`\label{lem:basic}` (2), `arxiv.tex:621`), `s_v` is
  printed as `s_v ∈ {± χ_u}` instead of `s_v ∈ {± χ_v}`.
  `basic_pair_mem_feasibleStepSet_tfae` formalizes the intended statement `s_v ∈ {± χ_v}`, and
  `lemBasic_printed_witness_fin2` shows that the printed `s_v ∈ {± χ_u}` statement fails on
  `Fin 2`.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

section BasicSteps

variable {V : Type*} [Fintype V]

private lemma dotProduct_intCast_single_real' [DecidableEq V]
    (u : V) (a : ℤ) (y : V → ℝ) :
    Pi.intCastAddMonoidHom V (Pi.single u a) ⬝ᵥ y = (a : ℝ) * y u := by
  simp only [dotProduct, Pi.intCastAddMonoidHom_apply]
  rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [Pi.single_eq_of_ne hwu])
    (fun hu ↦ absurd (Finset.mem_univ u) hu), Pi.single_eq_same]

private lemma dotProduct_intCast_single_add_single_real' [DecidableEq V]
    (u v : V) (a b : ℤ) (y : V → ℝ) :
    Pi.intCastAddMonoidHom V (Pi.single u a + Pi.single v b) ⬝ᵥ y =
      (a : ℝ) * y u + (b : ℝ) * y v := by
  rw [map_add, add_dotProduct, dotProduct_intCast_single_real', dotProduct_intCast_single_real']

private lemma dotProduct_single_int' [DecidableEq V]
    (u : V) (a : ℤ) (y : V → ℤ) :
    (Pi.single u a : V → ℤ) ⬝ᵥ y = a * y u := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [Pi.single_eq_of_ne hwu])
    (fun hu ↦ absurd (Finset.mem_univ u) hu), Pi.single_eq_same]

private lemma signType_real_mul_self_of_ne_zero' {s : SignType} (hs : s ≠ 0) :
    (s : ℝ) * (s : ℝ) = 1 := by
  cases s <;> simp_all

private lemma signType_int_mem_neg_one_one' {s : SignType} (hs : s ≠ 0) :
    (s : ℤ) ∈ ({-1, 1} : Set ℤ) := by
  cases s <;> simp_all

private lemma signType_eq_one_or_neg_one {s : SignType} (hs : s ≠ 0) :
    s = 1 ∨ s = -1 := by
  cases s with
  | zero => exact absurd rfl hs
  | pos => exact Or.inl rfl
  | neg => exact Or.inr rfl

private lemma signType_neg_ne_zero {s : SignType} (hs : s ≠ 0) : -s ≠ 0 :=
  mt SignType.neg_eq_zero_iff.mp hs

private lemma signType_int_mul_le_one (a b : SignType) : (a : ℤ) * (b : ℤ) ≤ 1 := by
  cases a <;> cases b <;> decide

private lemma signType_int_mul_nonpos_of_ne {s a : SignType} (hs : s ≠ 0) (hne : a ≠ s) :
    (s : ℤ) * (a : ℤ) ≤ 0 := by
  cases s <;> cases a <;> simp_all

private lemma signType_eq_of_int_mul_eq_one {s a : SignType} (hs : s ≠ 0)
    (h : (s : ℤ) * (a : ℤ) = 1) : a = s := by
  cases s <;> cases a <;> simp_all

private lemma signType_eq_neg_of_one_add_mul_nonpos {sv dv : SignType} (hsv : sv ≠ 0)
    (hle : (1 : ℝ) + (sv : ℝ) * (dv : ℝ) ≤ 0) : dv = -sv := by
  cases sv <;> cases dv <;> simp_all <;> norm_num at hle

private lemma signType_eq_cases_of_mul_add_mul_eq_one {su sv a b : SignType}
    (hsu : su ≠ 0) (hsv : sv ≠ 0) (h : (su : ℤ) * (a : ℤ) + (sv : ℤ) * (b : ℤ) = 1) :
    (a = su ∧ b = 0) ∨ (a = 0 ∧ b = sv) := by
  cases su <;> cases sv <;> cases a <;> cases b <;> simp_all

private lemma signSqcup_idem_local (a : SignType) : signSqcup a a = a := by
  cases a <;> rfl

/-- Single-coordinate step criterion: for `p ∈ B = P(f) ∩ ℤ^V`, `u ∈ V`, and `s ∈ {± 1}`,
membership `± χ_u ∈ Φ_B(p)`, positive-ray feasibility `p + ε (± χ_u) ∈ P(f)`, and
`dep(p, u, ± 1) = 0` are equivalent. -/
theorem basic_single_mem_feasibleStepSet_tfae [DecidableEq V]
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {B : Set (V → ℤ)}
    (hB : B = {q : V → ℤ | Pi.intCastAddMonoidHom V q ∈ intBisubmodularPolyhedron f})
    {p : V → ℤ} (hp : p ∈ B) (u : V) {s : SignType} (hs : s ≠ 0) :
    let step := Pi.single u (s : ℤ)
    List.TFAE
      [step ∈ feasibleStepSet B p,
       ∃ ε : ℝ, 0 < ε ∧
         Pi.intCastAddMonoidHom V p + ε • Pi.intCastAddMonoidHom V step ∈
           intBisubmodularPolyhedron f,
       depSign (castIntBisubFun f) (Pi.intCastAddMonoidHom V p) u s = 0] := by
  intro step
  let p_ℝ := Pi.intCastAddMonoidHom V p
  let f_ℝ := castIntBisubFun f
  have hp_P : p_ℝ ∈ intBisubmodularPolyhedron f := by rw [hB] at hp; exact hp
  have hf_ℝ : IsBisubmodular f_ℝ := hf.isBisubmodular_castIntBisubFun
  have hs_int : (s : ℤ) ∈ ({-1, 1} : Set ℤ) := signType_int_mem_neg_one_one' hs
  have hstep_root : step ∈ rootStepSet V := single_mem_rootStepSet u hs_int
  tfae_have 1 → 2 := fun hstep ↦ by
    have hp_step : p + step ∈ B := (mem_feasibleStepSet_iff.mp hstep).2
    rw [hB] at hp_step
    refine ⟨1, one_pos, ?_⟩
    simpa [p_ℝ, map_add] using hp_step
  tfae_have 2 → 3 := fun ⟨ε, hε, hmem⟩ ↦ by
    have hact := (exists_pos_smul_mem_bisubmodularPolyhedron_iff hp_P).mp ⟨ε, hε, hmem⟩
    rw [depSign_eq_zero_iff hf_ℝ hp_P hs, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx_act, hxu⟩
    have hle := hact x hx_act
    have hdot : Pi.intCastAddMonoidHom V step ⬝ᵥ signVecReal x = 1 := by
      simp only [step, dotProduct_intCast_single_real', signVecReal_apply, SignType.intCast_cast,
        hxu]
      exact signType_real_mul_self_of_ne_zero' hs
    linarith
  tfae_have 3 → 1 := fun hdep0 ↦ by
    rw [depSign_eq_zero_iff hf_ℝ hp_P hs, Set.eq_empty_iff_forall_notMem] at hdep0
    refine mem_feasibleStepSet_iff.mpr ⟨hstep_root, ?_⟩
    rw [hB, Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro x
    have hpx := mem_intBisubmodularPolyhedron_intCast_iff.mp hp_P x
    have hstep_dot : step ⬝ᵥ signVecInt x = (s : ℤ) * (x u : ℤ) := by
      simp only [step, dotProduct_single_int', signVecInt_apply]
    rw [add_dotProduct, hstep_dot]
    cases hfx : f x with
    | top => exact le_top
    | coe c =>
      rw [hfx, WithTop.coe_le_coe] at hpx
      rw [WithTop.coe_le_coe]
      by_cases hxu : x u = s
      · have hne : ((p ⬝ᵥ signVecInt x : ℤ) : ℝ) ≠ (c : ℝ) := fun heq ↦ by
          have hx_act : x ∈ activeSignSet f_ℝ p_ℝ := by
            dsimp only [f_ℝ]
            rw [mem_activeSignSet_iff, castIntBisubFun_apply, hfx, WithTop.map_coe]
            simpa [p_ℝ, dotProduct, signVecReal_apply, signVecInt_apply] using
              congrArg (WithTop.some : ℝ → WithTop ℝ) heq
          exact hdep0 x ⟨hx_act, hxu⟩
        have hlt : p ⬝ᵥ signVecInt x < c := lt_of_le_of_ne hpx fun heq ↦
          hne (by exact_mod_cast heq)
        have hmul : (s : ℤ) * (x u : ℤ) = 1 := by
          rw [hxu]; rcases signType_eq_one_or_neg_one hs with rfl | rfl <;> simp
        omega
      · have hmul : (s : ℤ) * (x u : ℤ) ≤ 0 := signType_int_mul_nonpos_of_ne hs hxu
        omega
  tfae_finish

/-- Two-coordinate step criterion: for `p ∈ B = P(f) ∩ ℤ^V`, distinct `u ≠ v`, and nonzero
`su, sv : SignType` such that `p + su χ_u ∉ B`, membership `su χ_u + sv χ_v ∈ Φ_B(p)`,
positive-ray feasibility `p + ε (su χ_u + sv χ_v) ∈ P(f)`, and `-sv χ_v ⪯ dep(p, u, su)` are
equivalent. -/
theorem basic_pair_mem_feasibleStepSet_tfae [DecidableEq V]
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {B : Set (V → ℤ)}
    (hB : B = {q : V → ℤ | Pi.intCastAddMonoidHom V q ∈ intBisubmodularPolyhedron f})
    {p : V → ℤ} (hp : p ∈ B) {u v : V} (huv : u ≠ v)
    {su sv : SignType} (hsu : su ≠ 0) (hsv : sv ≠ 0)
    (hnot : p + Pi.single u (su : ℤ) ∉ B) :
    let step := Pi.single u (su : ℤ) + Pi.single v (sv : ℤ)
    List.TFAE
      [step ∈ feasibleStepSet B p,
       ∃ ε : ℝ, 0 < ε ∧
         Pi.intCastAddMonoidHom V p + ε • Pi.intCastAddMonoidHom V step ∈
           intBisubmodularPolyhedron f,
       SignVecLe (Pi.single v (-sv))
         (depSign (castIntBisubFun f) (Pi.intCastAddMonoidHom V p) u su)] := by
  intro step
  let p_ℝ := Pi.intCastAddMonoidHom V p
  let f_ℝ := castIntBisubFun f
  let d := depSign f_ℝ p_ℝ u su
  have hp_P : p_ℝ ∈ intBisubmodularPolyhedron f := by rw [hB] at hp; exact hp
  have hf_ℝ : IsBisubmodular f_ℝ := hf.isBisubmodular_castIntBisubFun
  have hsu_int : (su : ℤ) ∈ ({-1, 1} : Set ℤ) := signType_int_mem_neg_one_one' hsu
  have hsv_int : (sv : ℤ) ∈ ({-1, 1} : Set ℤ) := signType_int_mem_neg_one_one' hsv
  have hstep_root : step ∈ rootStepSet V :=
    single_add_single_mem_rootStepSet huv hsu_int hsv_int
  have hnot_step : Pi.single u (su : ℤ) ∉ feasibleStepSet B p := fun h ↦
    hnot (mem_feasibleStepSet_iff.mp h).2
  have hd_ne : d ≠ 0 := by
    intro h0
    have h1 := ((basic_single_mem_feasibleStepSet_tfae hf hB hp u hsu).out 3 1).mp h0
    exact hnot_step h1
  have hd_nonempty : {x ∈ activeSignSet f_ℝ p_ℝ | x u = su}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun hempty ↦ hd_ne ((depSign_eq_zero_iff hf_ℝ hp_P hsu).mpr hempty)
  have hd_mem := depSign_mem_activeSignSet_of_nonempty hf_ℝ hp_P hd_nonempty
  tfae_have 1 → 2 := fun hstep ↦ by
    have hp_step : p + step ∈ B := (mem_feasibleStepSet_iff.mp hstep).2
    rw [hB] at hp_step
    refine ⟨1, one_pos, ?_⟩
    simpa [p_ℝ, map_add] using hp_step
  tfae_have 2 → 3 := fun ⟨ε, hε, hmem⟩ ↦ by
    have hact := (exists_pos_smul_mem_bisubmodularPolyhedron_iff hp_P).mp ⟨ε, hε, hmem⟩
    have hle := hact d hd_mem.1
    have hdot : Pi.intCastAddMonoidHom V step ⬝ᵥ signVecReal d =
        (su : ℝ) * (d u : ℝ) + (sv : ℝ) * (d v : ℝ) := by
      simp only [step, dotProduct_intCast_single_add_single_real', signVecReal_apply,
        SignType.intCast_cast]
    have hdu : d u = su := hd_mem.2
    rw [hdot, hdu, signType_real_mul_self_of_ne_zero' hsu] at hle
    have hdv : d v = -sv := signType_eq_neg_of_one_add_mul_nonpos hsv hle
    exact (single_signVecLe_iff (signType_neg_ne_zero hsv)).mpr hdv
  tfae_have 3 → 1 := fun hle ↦ by
    have hdv : d v = -sv := (single_signVecLe_iff (signType_neg_ne_zero hsv)).mp hle
    refine mem_feasibleStepSet_iff.mpr ⟨hstep_root, ?_⟩
    rw [hB, Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro x
    have hpx := mem_intBisubmodularPolyhedron_intCast_iff.mp hp_P x
    have hstep_dot : step ⬝ᵥ signVecInt x = (su : ℤ) * (x u : ℤ) + (sv : ℤ) * (x v : ℤ) := by
      simp only [step, add_dotProduct, dotProduct_single_int', signVecInt_apply]
    rw [add_dotProduct, hstep_dot]
    cases hfx : f x with
    | top => exact le_top
    | coe c =>
      rw [hfx, WithTop.coe_le_coe] at hpx
      rw [WithTop.coe_le_coe]
      have hxu_bd : (su : ℤ) * (x u : ℤ) ≤ 1 := signType_int_mul_le_one su (x u)
      have hxv_bd : (sv : ℤ) * (x v : ℤ) ≤ 1 := signType_int_mul_le_one sv (x v)
      by_cases hsum_le0 : (su : ℤ) * (x u : ℤ) + (sv : ℤ) * (x v : ℤ) ≤ 0
      · omega
      · push Not at hsum_le0
        have hnot_act_of_zero : ∀ y : V → SignType, y u = su → y v = 0 →
            y ∉ activeSignSet f_ℝ p_ℝ := fun y hyu hyv hy_act ↦ by
          have hy_le :=
            signVecLe_iff_forall.mp (depSign_signVecLe_of_mem hy_act hyu) v
              (by change d v ≠ 0; rw [hdv]; exact signType_neg_ne_zero hsv)
          change d v = y v at hy_le
          rw [hyv, hdv] at hy_le
          exact signType_neg_ne_zero hsv hy_le
        rcases eq_or_lt_of_le (by omega : (su : ℤ) * (x u : ℤ) + (sv : ℤ) * (x v : ℤ) ≤ 2) with
            h2 | h1
        · have hx_uv : x u = su ∧ x v = sv := by
            have h1u : (su : ℤ) * (x u : ℤ) = 1 := by omega
            have h1v : (sv : ℤ) * (x v : ℤ) = 1 := by omega
            exact ⟨signType_eq_of_int_mul_eq_one hsu h1u, signType_eq_of_int_mul_eq_one hsv h1v⟩
          have hsub_f := hf.submod d x
          have hdu : d u = su := hd_mem.2
          have hcap_uv : vecSqcap d x u = su ∧ vecSqcap d x v = 0 := by
            refine ⟨?_, ?_⟩
            · rw [vecSqcap_apply, hdu, hx_uv.1, signSqcap_idem]
            · rw [vecSqcap_apply, hdv, hx_uv.2, signSqcap_comm, signSqcap_neg_self]
          have hcup_uv : vecSqcup d x u = su ∧ vecSqcup d x v = 0 := by
            refine ⟨?_, ?_⟩
            · rw [vecSqcup_apply, hdu, hx_uv.1, signSqcup_idem_local]
            · rw [vecSqcup_apply, hdv, hx_uv.2, signSqcup_comm, signSqcup_neg_self]
          have hcap_lt : ((p ⬝ᵥ signVecInt (vecSqcap d x) : ℤ) : WithTop ℤ) <
              f (vecSqcap d x) := by
            have hle := mem_intBisubmodularPolyhedron_intCast_iff.mp hp_P (vecSqcap d x)
            refine lt_of_le_of_ne hle fun heq ↦
              hnot_act_of_zero (vecSqcap d x) hcap_uv.1 hcap_uv.2 ?_
            dsimp only [f_ℝ]
            rw [mem_activeSignSet_iff, castIntBisubFun_apply, ← heq, WithTop.map_coe]
            simp [p_ℝ, dotProduct, signVecReal_apply, signVecInt_apply]
          have hcup_lt : ((p ⬝ᵥ signVecInt (vecSqcup d x) : ℤ) : WithTop ℤ) <
              f (vecSqcup d x) := by
            have hle := mem_intBisubmodularPolyhedron_intCast_iff.mp hp_P (vecSqcup d x)
            refine lt_of_le_of_ne hle fun heq ↦
              hnot_act_of_zero (vecSqcup d x) hcup_uv.1 hcup_uv.2 ?_
            dsimp only [f_ℝ]
            rw [mem_activeSignSet_iff, castIntBisubFun_apply, ← heq, WithTop.map_coe]
            simp [p_ℝ, dotProduct, signVecReal_apply, signVecInt_apply]
          have hd_act := hd_mem.1
          change ((p_ℝ ⬝ᵥ signVecReal d : ℝ) : WithTop ℝ) = castIntBisubFun f d at hd_act
          have hfd_ne : f d ≠ ⊤ := fun ht ↦ by
            simp [castIntBisubFun_apply, ht] at hd_act
          lift f d to ℤ using hfd_ne with cd hfd
          have hne_cap : f (vecSqcap d x) ≠ ⊤ := fun ht ↦ by
            rw [ht, WithTop.top_add, hfx, ← WithTop.coe_add] at hsub_f
            exact not_le_of_gt (WithTop.coe_lt_top _) hsub_f
          have hne_cup : f (vecSqcup d x) ≠ ⊤ := fun ht ↦ by
            rw [ht, WithTop.add_top, hfx, ← WithTop.coe_add] at hsub_f
            exact not_le_of_gt (WithTop.coe_lt_top _) hsub_f
          lift f (vecSqcap d x) to ℤ using hne_cap with c1 hc1
          lift f (vecSqcup d x) to ℤ using hne_cup with c2 hc2
          have hpd : p ⬝ᵥ signVecInt d = cd := by
            rw [castIntBisubFun_apply, ← hfd, WithTop.map_coe, WithTop.coe_eq_coe] at hd_act
            have hd_real : ((p ⬝ᵥ signVecInt d : ℤ) : ℝ) = (cd : ℝ) := by
              simpa [p_ℝ, dotProduct, signVecReal_apply, signVecInt_apply] using hd_act
            exact_mod_cast hd_real
          rw [WithTop.coe_lt_coe] at hcap_lt hcup_lt
          rw [hfx, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hsub_f
          have hdot_mod : p ⬝ᵥ signVecInt (vecSqcap d x) + p ⬝ᵥ signVecInt (vecSqcup d x) =
              p ⬝ᵥ signVecInt d + p ⬝ᵥ signVecInt x := by
            rw [← dotProduct_add, signVecInt_vecSqcap_add_vecSqcup, dotProduct_add]
          omega
        · have h1eq : (su : ℤ) * (x u : ℤ) + (sv : ℤ) * (x v : ℤ) = 1 := by omega
          have hx_not_act : x ∉ activeSignSet f_ℝ p_ℝ := by
            intro hx_act
            have hcases := signType_eq_cases_of_mul_add_mul_eq_one hsu hsv h1eq
            rcases hcases with ⟨hxu, hxv⟩ | ⟨hxu, hxv⟩
            · exact hnot_act_of_zero x hxu hxv hx_act
            · have hcup := vecSqcup_mem_activeSignSet hf_ℝ hp_P hd_mem.1 hx_act
              have hcup_u : vecSqcup d x u = su := by
                rw [vecSqcup_apply, hxu, signSqcup_zero_right]; exact hd_mem.2
              have hcup_v : vecSqcup d x v = 0 := by
                rw [vecSqcup_apply, hdv, hxv, signSqcup_comm, signSqcup_neg_self]
              exact hnot_act_of_zero (vecSqcup d x) hcup_u hcup_v hcup
          have hlt : p ⬝ᵥ signVecInt x < c := lt_of_le_of_ne hpx fun heq ↦ by
            apply hx_not_act
            dsimp only [f_ℝ]
            rw [mem_activeSignSet_iff, castIntBisubFun_apply, hfx, WithTop.map_coe,
              WithTop.coe_eq_coe]
            simpa [p_ℝ, dotProduct, signVecReal_apply, signVecInt_apply] using
              congrArg (Int.cast : ℤ → ℝ) heq
          omega
  tfae_finish

/-- Witness on `Fin 2` demonstrating that replacing `s_v ∈ {± χ_v}` by `s_v ∈ {± χ_u}` in the
two-coordinate step criterion fails: for `B` the integer points of the unit 2-simplex, `p = 0`,
`u = 0`, `v = 1` (`u ≠ v`), `su = -1`, `sv = 1`, we have `p - χ_0 ∉ B`, `-χ_0 ⪯ dep(p, 0, -1)`,
and `p + ε • 0 ∈ P(f)`, yet `(-1) χ_0 + 1 χ_0 = 0 ∉ Φ_B(p)`. -/
theorem lemBasic_printed_witness_fin2 :
    let B : Set (Fin 2 → ℤ) :=
      {q : Fin 2 → ℤ | Pi.intCastAddMonoidHom (Fin 2) q ∈
        intBisubmodularPolyhedron unitSimplexBisubFun}
    let p : Fin 2 → ℤ := 0
    let u : Fin 2 := 0
    let v : Fin 2 := 1
    let su : SignType := -1
    let sv : SignType := 1
    let step : Fin 2 → ℤ := Pi.single u (su : ℤ) + Pi.single u (sv : ℤ)
    p ∈ B ∧ u ≠ v ∧ p + Pi.single u (su : ℤ) ∉ B ∧
      SignVecLe (Pi.single u (-sv))
        (depSign (castIntBisubFun unitSimplexBisubFun) (Pi.intCastAddMonoidHom (Fin 2) p) u su) ∧
      (∃ ε : ℝ, 0 < ε ∧
        Pi.intCastAddMonoidHom (Fin 2) p + ε • Pi.intCastAddMonoidHom (Fin 2) step ∈
          intBisubmodularPolyhedron unitSimplexBisubFun) ∧
      step ∉ feasibleStepSet B p := by
  intro B p u v su sv step
  have huv : u ≠ v := by decide
  have hp : p ∈ B := by
    rw [Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro x
    simp only [p, zero_dotProduct, unitSimplexBisubFun_apply]
    split_ifs <;> decide
  have hnot : p + Pi.single u (su : ℤ) ∉ B := by
    rw [Set.mem_ofPred_eq, mem_intBisubmodularPolyhedron_intCast_iff]
    intro h
    have hx := h (Pi.single 0 (-1))
    have hdot : (p + Pi.single u (su : ℤ)) ⬝ᵥ signVecInt (Pi.single (0 : Fin 2) (-1 : SignType)) =
        (1 : ℤ) := by
      simp [p, u, su, dotProduct, Fin.sum_univ_two, signVecInt_apply]
    have hf : unitSimplexBisubFun (Pi.single (0 : Fin 2) (-1 : SignType)) = (0 : ℤ) := by
      simp
    rw [hdot, hf, WithTop.coe_le_coe] at hx
    omega
  have hdep : SignVecLe (Pi.single u (-sv))
      (depSign (castIntBisubFun unitSimplexBisubFun)
        (Pi.intCastAddMonoidHom (Fin 2) p) u su) := by
    rw [signVecLe_iff_forall]
    intro w hw
    have hwu : w = 0 := by by_contra hne; exact hw (by simp [u, hne])
    subst hwu
    have h_act : Pi.single (0 : Fin 2) (-1 : SignType) ∈
        activeSignSet (castIntBisubFun unitSimplexBisubFun) (Pi.intCastAddMonoidHom (Fin 2) p) := by
      rw [mem_activeSignSet_iff, castIntBisubFun_apply]
      have hf : unitSimplexBisubFun (Pi.single (0 : Fin 2) (-1 : SignType)) = (0 : ℤ) := by
        simp
      rw [hf, WithTop.map_coe]
      simp [p]
    have hp_P : Pi.intCastAddMonoidHom (Fin 2) p ∈
        bisubmodularPolyhedron (castIntBisubFun unitSimplexBisubFun) := hp
    have hne_0 : {x ∈ activeSignSet (castIntBisubFun unitSimplexBisubFun)
        (Pi.intCastAddMonoidHom (Fin 2) p) | x u = su}.Nonempty :=
      ⟨Pi.single (0 : Fin 2) (-1 : SignType), h_act, by decide⟩
    have hmem := depSign_mem_activeSignSet_of_nonempty
      isIntBisubmodular_unitSimplexBisubFun.isBisubmodular_castIntBisubFun hp_P hne_0
    simpa [u, su, sv] using hmem.2.symm
  have hzero : step = 0 := by ext i; fin_cases i <;> simp [step, u, su, sv]
  have hray : ∃ ε : ℝ, 0 < ε ∧
      Pi.intCastAddMonoidHom (Fin 2) p + ε • Pi.intCastAddMonoidHom (Fin 2) step ∈
        intBisubmodularPolyhedron unitSimplexBisubFun := by
    refine ⟨1, one_pos, ?_⟩
    rw [hzero, map_zero, smul_zero, add_zero]
    have hp0 : (0 : Fin 2 → ℝ) ∈ intBisubmodularPolyhedron unitSimplexBisubFun := by
      have h : Pi.intCastAddMonoidHom (Fin 2) p ∈
          intBisubmodularPolyhedron unitSimplexBisubFun := hp
      dsimp only [p] at h
      rwa [map_zero] at h
    exact hp0
  have hstep_not : step ∉ feasibleStepSet B p := by
    intro h
    rw [hzero] at h
    exact zero_notMem_rootStepSet (mem_feasibleStepSet_iff.mp h).1
  exact ⟨hp, huv, hnot, hdep, hray, hstep_not⟩

/-- Equality between the conic hull of feasible unit/two-coordinate steps `cone(Φ_B(p))` and the
polyhedral tangent cone of `P(f)` at an integer point `p ∈ B = P(f) ∩ ℤ^V`. -/
theorem cone_feasibleStepSet_eq_polyTangentCone
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {B : Set (V → ℤ)}
    (hB : B = {q : V → ℤ | Pi.intCastAddMonoidHom V q ∈ intBisubmodularPolyhedron f})
    {p : V → ℤ} (hp : p ∈ B) :
    (PointedCone.hull ℝ (Pi.intCastAddMonoidHom V '' feasibleStepSet B p) : Set (V → ℝ)) =
      polyTangentCone (intBisubmodularPolyhedron f) (Pi.intCastAddMonoidHom V p) := by
  classical
  let p_ℝ := Pi.intCastAddMonoidHom V p
  have hp_P : p_ℝ ∈ intBisubmodularPolyhedron f := by rw [hB] at hp; exact hp
  rw [intBisubmodularPolyhedron_def,
    polyTangentCone_bisubmodularPolyhedron_eq hf.isBisubmodular_castIntBisubFun hp_P]
  apply Set.Subset.antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    refine PointedCone.subset_hull ⟨α, ⟨(mem_feasibleStepSet_iff.mp hα).1, 1, one_pos, ?_⟩, rfl⟩
    have hpα := (mem_feasibleStepSet_iff.mp hα).2
    rw [hB] at hpα
    simpa [p_ℝ, map_add, intBisubmodularPolyhedron_def] using hpα
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, ⟨hα_root, ε, hε, hmem⟩, rfl⟩
    change Pi.intCastAddMonoidHom V α ∈
      PointedCone.hull ℝ (Pi.intCastAddMonoidHom V '' feasibleStepSet B p)
    rcases mem_rootStepSet_iff_single_or_pair.mp hα_root with
        ⟨u, su, hsu, rfl⟩ | ⟨u, v, huv, su, hsu, sv, hsv, rfl⟩
    · let su_s : SignType := SignType.sign su
      have hsu_ne : su_s ≠ 0 := by rcases hsu with rfl | rfl <;> decide
      have hsu_eq : (su_s : ℤ) = su := by rcases hsu with rfl | rfl <;> decide
      have hmem' : ∃ ε : ℝ, 0 < ε ∧
          p_ℝ + ε • Pi.intCastAddMonoidHom V (Pi.single u (su_s : ℤ)) ∈
            intBisubmodularPolyhedron f := by
        refine ⟨ε, hε, ?_⟩
        simpa [hsu_eq, intBisubmodularPolyhedron_def] using hmem
      have hstep := ((basic_single_mem_feasibleStepSet_tfae hf hB hp u hsu_ne).out 2 1).mp hmem'
      rw [← hsu_eq]
      exact PointedCone.subset_hull ⟨_, hstep, rfl⟩
    · let su_s : SignType := SignType.sign su
      let sv_s : SignType := SignType.sign sv
      have hsu_ne : su_s ≠ 0 := by rcases hsu with rfl | rfl <;> decide
      have hsv_ne : sv_s ≠ 0 := by rcases hsv with rfl | rfl <;> decide
      have hsu_eq : (su_s : ℤ) = su := by rcases hsu with rfl | rfl <;> decide
      have hsv_eq : (sv_s : ℤ) = sv := by rcases hsv with rfl | rfl <;> decide
      by_cases h1 : Pi.single u su ∈ feasibleStepSet B p
      · by_cases h2 : Pi.single v sv ∈ feasibleStepSet B p
        · rw [map_add]
          exact (PointedCone.hull ℝ _).add_mem (PointedCone.subset_hull ⟨_, h1, rfl⟩)
            (PointedCone.subset_hull ⟨_, h2, rfl⟩)
        · have hnot2 : p + Pi.single v (sv_s : ℤ) ∉ B := fun hm ↦
            h2 (mem_feasibleStepSet_iff.mpr
              ⟨single_mem_rootStepSet v hsv, by simpa [hsv_eq] using hm⟩)
          have hmem' : ∃ ε : ℝ, 0 < ε ∧
              p_ℝ + ε • Pi.intCastAddMonoidHom V
                (Pi.single v (sv_s : ℤ) + Pi.single u (su_s : ℤ)) ∈
                  intBisubmodularPolyhedron f := by
            refine ⟨ε, hε, ?_⟩
            simpa [hsu_eq, hsv_eq, add_comm, intBisubmodularPolyhedron_def] using hmem
          have hstep :=
            ((basic_pair_mem_feasibleStepSet_tfae hf hB hp huv.symm hsv_ne hsu_ne hnot2).out
              2 1).mp hmem'
          rw [← hsu_eq, ← hsv_eq, add_comm (Pi.single u _)]
          exact PointedCone.subset_hull ⟨_, hstep, rfl⟩
      · have hnot1 : p + Pi.single u (su_s : ℤ) ∉ B := fun hm ↦
          h1 (mem_feasibleStepSet_iff.mpr
            ⟨single_mem_rootStepSet u hsu, by simpa [hsu_eq] using hm⟩)
        have hmem' : ∃ ε : ℝ, 0 < ε ∧
            p_ℝ + ε • Pi.intCastAddMonoidHom V
              (Pi.single u (su_s : ℤ) + Pi.single v (sv_s : ℤ)) ∈
                intBisubmodularPolyhedron f := by
          refine ⟨ε, hε, ?_⟩
          simpa [hsu_eq, hsv_eq, intBisubmodularPolyhedron_def] using hmem
        have hstep :=
          ((basic_pair_mem_feasibleStepSet_tfae hf hB hp huv hsu_ne hsv_ne hnot1).out 2 1).mp hmem'
        rw [← hsu_eq, ← hsv_eq]
        exact PointedCone.subset_hull ⟨_, hstep, rfl⟩

private lemma ne_of_single_add_single_mem_rootStepSet [DecidableEq V]
    {u v : V} {su sv : SignType} (hsu : su ≠ 0) (hsv : sv ≠ 0)
    (h : Pi.single u (su : ℤ) + Pi.single v (sv : ℤ) ∈ rootStepSet V) : u ≠ v := by
  intro heq; subst heq
  have hcoord := (mem_rootStepSet_iff.mp h).1 u
  have hnorm := (mem_rootStepSet_iff.mp h).2
  have hsum : Pi.single u (su : ℤ) + Pi.single u (sv : ℤ) =
      (Pi.single u ((su : ℤ) + (sv : ℤ)) : V → ℤ) := by
    ext w; by_cases hw : w = u <;> simp [hw]
  rw [hsum] at hcoord hnorm
  rw [l1NormInt_single] at hnorm
  simp only [Pi.single_eq_same, Set.mem_insert_iff, Set.mem_singleton_iff] at hcoord
  rcases signType_eq_one_or_neg_one hsu with rfl | rfl <;>
    rcases signType_eq_one_or_neg_one hsv with rfl | rfl <;>
    simp only [SignType.coe_one, SignType.coe_neg_one] at hcoord hnorm <;>
    omega

private lemma eq_of_single_ne_neg_single {V : Type*} [DecidableEq V] {u : V} {su sw : SignType}
    (hsu : su ≠ 0) (hsw : sw ≠ 0)
    (hneq : (Pi.single u (su : ℤ) : V → ℤ) ≠ -Pi.single u (sw : ℤ)) : su = sw := by
  rcases signType_eq_one_or_neg_one hsu with rfl | rfl <;>
    rcases signType_eq_one_or_neg_one hsw with rfl | rfl
  · rfl
  · exfalso; apply hneq; ext z; by_cases hz : z = u <;> simp [hz]
  · exfalso; apply hneq; ext z; by_cases hz : z = u <;> simp [hz]
  · rfl

/-- Cancellation of a feasible unit step: if `s_u ∈ Φ_B(p)` and `-s_u + s_v ∈ Φ_B(p)`, then
`s_v ∈ Φ_B(p)`. -/
theorem mem_feasibleStepSet_of_add_neg_single [DecidableEq V]
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {B : Set (V → ℤ)}
    (hB : B = {q : V → ℤ | Pi.intCastAddMonoidHom V q ∈ intBisubmodularPolyhedron f})
    {p : V → ℤ} (hp : p ∈ B) {u v : V} {su sv : SignType} (hsu : su ≠ 0) (hsv : sv ≠ 0)
    (h1 : Pi.single u (su : ℤ) ∈ feasibleStepSet B p)
    (h2 : -Pi.single u (su : ℤ) + Pi.single v (sv : ℤ) ∈ feasibleStepSet B p) :
    Pi.single v (sv : ℤ) ∈ feasibleStepSet B p := by
  have huv : u ≠ v := ne_of_single_add_single_mem_rootStepSet (signType_neg_ne_zero hsu) hsv
    (by simpa [SignType.coe_neg, Pi.single_neg] using (mem_feasibleStepSet_iff.mp h2).1)
  by_contra hnot_mem
  have hnot_B : p + Pi.single v (sv : ℤ) ∉ B := fun hm ↦ hnot_mem <|
    mem_feasibleStepSet_iff.mpr ⟨single_mem_rootStepSet v (signType_int_mem_neg_one_one' hsv), hm⟩
  have h2' : Pi.single v (sv : ℤ) + Pi.single u ((-su : SignType) : ℤ) ∈ feasibleStepSet B p := by
    simpa [add_comm, SignType.coe_neg, Pi.single_neg] using h2
  have hle :=
    ((basic_pair_mem_feasibleStepSet_tfae hf hB hp huv.symm hsv (signType_neg_ne_zero hsu)
      hnot_B).out 1 3).mp h2'
  have hle' : SignVecLe (Pi.single u su)
      (depSign (castIntBisubFun f) (Pi.intCastAddMonoidHom V p) v sv) := by
    simpa using hle
  have hp_P : Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f := by
    rw [hB] at hp; exact hp
  have htrans := depSign_trans hf.isBisubmodular_castIntBisubFun hp_P hsu hsv hle'
  have hd0 := ((basic_single_mem_feasibleStepSet_tfae hf hB hp u hsu).out 1 3).mp h1
  rw [hd0, signVecLe_zero_iff] at htrans
  exact hsu (by simpa using congrFun htrans.1 u)

/-- Cancellation between two feasible 2-steps: if `s_u + s_v ∈ Φ_B(p)`, `-s_v + s_w ∈ Φ_B(p)`,
and `s_u ≠ -s_w`, then either `s_u + s_w ∈ Φ_B(p)` or both `s_u ∈ Φ_B(p)` and
`s_w ∈ Φ_B(p)`. -/
theorem pair_or_singles_mem_feasibleStepSet_of_cancel [DecidableEq V]
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {B : Set (V → ℤ)}
    (hB : B = {q : V → ℤ | Pi.intCastAddMonoidHom V q ∈ intBisubmodularPolyhedron f})
    {p : V → ℤ} (hp : p ∈ B) {u v w : V} {su sv sw : SignType}
    (hsu : su ≠ 0) (hsv : sv ≠ 0) (hsw : sw ≠ 0)
    (huv_mem : Pi.single u (su : ℤ) + Pi.single v (sv : ℤ) ∈ feasibleStepSet B p)
    (hvw_mem : -Pi.single v (sv : ℤ) + Pi.single w (sw : ℤ) ∈ feasibleStepSet B p)
    (hneq : (Pi.single u (su : ℤ) : V → ℤ) ≠ -Pi.single w (sw : ℤ)) :
    Pi.single u (su : ℤ) + Pi.single w (sw : ℤ) ∈ feasibleStepSet B p ∨
      (Pi.single u (su : ℤ) ∈ feasibleStepSet B p ∧
        Pi.single w (sw : ℤ) ∈ feasibleStepSet B p) := by
  have huv : u ≠ v := ne_of_single_add_single_mem_rootStepSet hsu hsv
    (mem_feasibleStepSet_iff.mp huv_mem).1
  have hvw : v ≠ w := ne_of_single_add_single_mem_rootStepSet (signType_neg_ne_zero hsv) hsw
    (by simpa [SignType.coe_neg, Pi.single_neg] using (mem_feasibleStepSet_iff.mp hvw_mem).1)
  have hp_P : Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f := by
    rw [hB] at hp; exact hp
  have hf_ℝ : IsBisubmodular (castIntBisubFun f) := hf.isBisubmodular_castIntBisubFun
  by_cases hu_mem : Pi.single u (su : ℤ) ∈ feasibleStepSet B p
  · by_cases hw_mem : Pi.single w (sw : ℤ) ∈ feasibleStepSet B p
    · exact Or.inr ⟨hu_mem, hw_mem⟩
    · refine Or.inl ?_
      have huw : u ≠ w := by
        intro h; subst h
        rw [← eq_of_single_ne_neg_single hsu hsw hneq] at hw_mem
        exact hw_mem hu_mem
      have hw_not_B : p + Pi.single w (sw : ℤ) ∉ B := fun hm ↦ hw_mem <|
        mem_feasibleStepSet_iff.mpr
          ⟨single_mem_rootStepSet w (signType_int_mem_neg_one_one' hsw), hm⟩
      have hvw_mem' : Pi.single w (sw : ℤ) + Pi.single v ((-sv : SignType) : ℤ) ∈
          feasibleStepSet B p := by
        simpa [add_comm, SignType.coe_neg, Pi.single_neg] using hvw_mem
      have hle_vw :=
        ((basic_pair_mem_feasibleStepSet_tfae hf hB hp hvw.symm hsw (signType_neg_ne_zero hsv)
          hw_not_B).out 1 3).mp hvw_mem'
      have hle_vw' : SignVecLe (Pi.single v sv)
          (depSign (castIntBisubFun f) (Pi.intCastAddMonoidHom V p) w sw) := by
        simpa using hle_vw
      have htrans_vw := depSign_trans hf_ℝ hp_P hsv hsw hle_vw'
      have hv_not_mem : Pi.single v (sv : ℤ) ∉ feasibleStepSet B p := fun hv_mem ↦ by
        have hd0 := ((basic_single_mem_feasibleStepSet_tfae hf hB hp v hsv).out 1 3).mp hv_mem
        rw [hd0, signVecLe_zero_iff] at htrans_vw
        exact hsv (by simpa using congrFun htrans_vw.1 v)
      have hv_not_B : p + Pi.single v (sv : ℤ) ∉ B := fun hm ↦ hv_not_mem <|
        mem_feasibleStepSet_iff.mpr
          ⟨single_mem_rootStepSet v (signType_int_mem_neg_one_one' hsv), hm⟩
      have hle_uv :=
        ((basic_pair_mem_feasibleStepSet_tfae hf hB hp huv.symm hsv hsu hv_not_B).out 1 3).mp
          (by simpa [add_comm] using huv_mem)
      have hle_wu := signVecLe_trans hle_uv htrans_vw.2
      have hstep :=
        ((basic_pair_mem_feasibleStepSet_tfae hf hB hp huw.symm hsw hsu hw_not_B).out 3 1).mp
          hle_wu
      simpa [add_comm] using hstep
  · have hu_not_B : p + Pi.single u (su : ℤ) ∉ B := fun hm ↦ hu_mem <|
      mem_feasibleStepSet_iff.mpr
        ⟨single_mem_rootStepSet u (signType_int_mem_neg_one_one' hsu), hm⟩
    have hle_uv :=
      ((basic_pair_mem_feasibleStepSet_tfae hf hB hp huv hsu hsv hu_not_B).out 1 3).mp huv_mem
    have htrans_uv := depSign_trans hf_ℝ hp_P (signType_neg_ne_zero hsv) hsu hle_uv
    have hnv_not_mem : Pi.single v ((-sv : SignType) : ℤ) ∉ feasibleStepSet B p :=
      fun hnv_mem ↦ by
        have hd0 := ((basic_single_mem_feasibleStepSet_tfae hf hB hp v
          (signType_neg_ne_zero hsv)).out 1 3).mp hnv_mem
        rw [hd0, signVecLe_zero_iff] at htrans_uv
        exact hsv (by simpa using congrFun htrans_uv.1 v)
    have hnv_not_B : p + Pi.single v ((-sv : SignType) : ℤ) ∉ B := fun hm ↦ hnv_not_mem <|
      mem_feasibleStepSet_iff.mpr ⟨single_mem_rootStepSet v
        (signType_int_mem_neg_one_one' (signType_neg_ne_zero hsv)), hm⟩
    have hvw_mem' : Pi.single v ((-sv : SignType) : ℤ) + Pi.single w (sw : ℤ) ∈
        feasibleStepSet B p := by
      simpa [SignType.coe_neg, Pi.single_neg] using hvw_mem
    have hle_vw :=
      ((basic_pair_mem_feasibleStepSet_tfae hf hB hp hvw (signType_neg_ne_zero hsv) hsw
        hnv_not_B).out 1 3).mp hvw_mem'
    have hle_uw := signVecLe_trans hle_vw htrans_uv.2
    have huw : u ≠ w := by
      intro h; subst h
      have hsu_sw := eq_of_single_ne_neg_single hsu hsw hneq
      have hne_u : {x ∈ activeSignSet (castIntBisubFun f) (Pi.intCastAddMonoidHom V p) |
          x u = su}.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hempty
        have hd0 : depSign (castIntBisubFun f) (Pi.intCastAddMonoidHom V p) u su = 0 :=
          (depSign_eq_zero_iff hf_ℝ hp_P hsu).mpr hempty
        exact hu_mem (((basic_single_mem_feasibleStepSet_tfae hf hB hp u hsu).out 3 1).mp hd0)
      have hdu := (depSign_mem_activeSignSet_of_nonempty hf_ℝ hp_P hne_u).2
      have hku := (single_signVecLe_iff (signType_neg_ne_zero hsw)).mp hle_uw
      rw [hdu, hsu_sw] at hku
      exact hsw (SignType.self_eq_neg_iff.mp hku)
    exact Or.inl
      (((basic_pair_mem_feasibleStepSet_tfae hf hB hp huw hsu hsw hu_not_B).out 3 1).mp hle_uw)

end BasicSteps

end Papers.arxiv_2303_06320
