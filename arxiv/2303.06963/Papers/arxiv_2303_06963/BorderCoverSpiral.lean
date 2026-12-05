module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.CoherentMVAlgebras

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Section 6.3: Border Cover, Squared-Spiral `ℤ`-Retracts, and Marra–Spada Lemma

Formalizes the geometric-algebraic Marra–Spada squared-spiral system for Section 6.3 of Flaminio
and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz logic and MV-algebras*,
`arXiv:2303.06963`):
- `borderSet`, `borderTerm`, `borderTerm_oneset`, `isRationalPolyhedronCube_borderSet`: boundary
  `ℬ ⊆ [0, 1]^2` of the unit square and its Łukasiewicz defining formula.
- `spiralDim`, `spiralCurve`, `spiralSet`, `zero_mem_spiralSet`, `isZRetract_spiralSet`,
  `isRationalPolyhedronCube_spiralSet`, `isProjectiveMV_spiralQuotient`: squared spirals
  `mathscr{P}_i ⊆ [0, 1]^{4(i+1)}`, realized as `ℤ`-retracts with projective quotients.
- `borderLoop`, `spiralProjZMap`, `spiralProjHom`, `spiralTransitionHom`: projections `h_i` and
  transition homomorphisms `p_{i+1}`.
- `no_backward_hom_spiral`, `exists_factor_of_isProjectiveMV`, `lemmaRephrasesGlue`: the three
  universal properties of `(h_i, p_{i+1})`.

## Main declarations

- `Papers.arxiv_2303_06963.borderSet`, `Papers.arxiv_2303_06963.borderTerm`
- `Papers.arxiv_2303_06963.spiralDim`, `Papers.arxiv_2303_06963.spiralCurve`,
  `Papers.arxiv_2303_06963.spiralSet`
- `Papers.arxiv_2303_06963.isZRetract_spiralSet`,
  `Papers.arxiv_2303_06963.isProjectiveMV_spiralQuotient`
- `Papers.arxiv_2303_06963.spiralProjHom`, `Papers.arxiv_2303_06963.spiralTransitionHom`
- `Papers.arxiv_2303_06963.no_backward_hom_spiral`,
  `Papers.arxiv_2303_06963.exists_factor_of_isProjectiveMV`
- `Papers.arxiv_2303_06963.lemmaRephrasesGlue`

## Source correspondence

- Section 6.3 border and squared-spiral setup (`main.tex:1338-1350`) — `borderSet`, `borderTerm`,
  `spiralDim`, `spiralCurve`, `spiralSet`, `isZRetract_spiralSet`, `isProjectiveMV_spiralQuotient`
- Lemma 6.14 (, `main.tex:1352-1360`) — `spiralProjHom`,
  `spiralTransitionHom`, `spiralTransitionHom_comp_spiralProjHom`, `no_backward_hom_spiral`,
  `exists_factor_of_isProjectiveMV`, `lemmaRephrasesGlue`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section BorderAndSpirals

open McNaughton

private noncomputable def clampUnit (r : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one r

private lemma coe_clampUnit (r : ℝ) : (clampUnit r : ℝ) = max 0 (min 1 r) := by
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one r : unitInterval) : ℝ) = max 0 (min 1 r)
  rw [Set.coe_projIcc]

private lemma coe_clampUnit_le0 {r : ℝ} (hr : r ≤ 0) : (clampUnit r : ℝ) = 0 := by
  rw [coe_clampUnit, min_eq_right (hr.trans zero_le_one), max_eq_left hr]

private lemma coe_clampUnit_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampUnit r : ℝ) = r := by
  rw [coe_clampUnit, min_eq_right h1, max_eq_right h0]

private lemma coe_clampUnit_ge1 {r : ℝ} (hr : 1 ≤ r) : (clampUnit r : ℝ) = 1 := by
  rw [coe_clampUnit, min_eq_left hr, max_eq_right zero_le_one]

private lemma coe_clampUnit_oneSub (u : ℝ) :
    (clampUnit (1 - u) : ℝ) = 1 - (clampUnit u : ℝ) := by
  rcases le_total u 0 with h0 | h0
  · rw [coe_clampUnit_le0 h0, coe_clampUnit_ge1 (by linarith), sub_zero]
  · rcases le_total u 1 with h1 | h1
    · rw [coe_clampUnit_mem h0 h1, coe_clampUnit_mem (by linarith) (by linarith)]
    · rw [coe_clampUnit_ge1 h1, coe_clampUnit_le0 (by linarith), sub_self]

private lemma coe_min_unitInterval (a b : unitInterval) :
    ((min a b : unitInterval) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Subtype.coe_le_coe.mpr h)]
  · rw [min_eq_right h, min_eq_right (Subtype.coe_le_coe.mpr h)]

private lemma coe_mvSub_icc (a b : unitInterval) :
    ((MVAlgebra.mvSub a b : unitInterval) : ℝ) = max ((a : ℝ) - (b : ℝ)) 0 := by
  rw [MVAlgebra.mvSub_def, coe_mvMul_icc, coe_mvNeg_icc]
  change max ((a : ℝ) + (1 - (b : ℝ)) - 1) 0 = max ((a : ℝ) - (b : ℝ)) 0; congr 1; ring

private lemma mvSup_icc_eq_one_iff (a b : unitInterval) :
    MVAlgebra.mvSup a b = MVAlgebra.mvOne ↔ a = MVAlgebra.mvOne ∨ b = MVAlgebra.mvOne := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hc := congrArg Subtype.val h; rw [coe_mvSup_icc, coe_mvOne_icc] at hc
    change max (a : ℝ) (b : ℝ) = 1 at hc
    rcases max_eq_iff.mp hc with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact Or.inl (Subtype.ext (ha.trans coe_mvOne_icc.symm))
    · exact Or.inr (Subtype.ext (hb.trans coe_mvOne_icc.symm))
  · rintro (rfl | rfl)
    · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _) (MVAlgebra.mvLe_mvSup_left _ _)
    · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _) (MVAlgebra.mvLe_mvSup_right _ _)

private lemma mvNeg_icc_eq_one_iff (a : unitInterval) :
    MVAlgebra.mvNeg a = MVAlgebra.mvOne ↔ a = MVAlgebra.mvZero :=
  ⟨fun h ↦ by have h' := congrArg MVAlgebra.mvNeg h; rwa [MVAlgebra.mvNeg_neg,
    MVAlgebra.mvNeg_one] at h', fun h ↦ by rw [h, ← MVAlgebra.mvOne_def]⟩

/-- Boundary `ℬ` of the unit square `[0, 1]^2`. -/
def borderSet : Set (Fin 2 → unitInterval) :=
  {x | x 0 = MVAlgebra.mvZero ∨ x 0 = MVAlgebra.mvOne ∨
    x 1 = MVAlgebra.mvZero ∨ x 1 = MVAlgebra.mvOne}

/-- Syntactic Łukasiewicz term `x₀ ∨ ¬x₀ ∨ x₁ ∨ ¬x₁` defining `borderSet`. -/
def borderTerm : MVTerm (Fin 2) :=
  MVTerm.sup (MVTerm.sup (.var 0) (.neg (.var 0))) (MVTerm.sup (.var 1) (.neg (.var 1)))

/-- The oneset of `borderTerm` equals `borderSet`. -/
theorem borderTerm_oneset : borderTerm.oneset = borderSet := by
  ext x; rw [MVTerm.mem_oneset_iff]
  change MVAlgebra.mvSup (MVAlgebra.mvSup (x 0) (MVAlgebra.mvNeg (x 0)))
    (MVAlgebra.mvSup (x 1) (MVAlgebra.mvNeg (x 1))) = MVAlgebra.mvOne ↔ x ∈ borderSet
  simp only [mvSup_icc_eq_one_iff, mvNeg_icc_eq_one_iff, borderSet, Set.mem_ofPred_eq]; tauto

/-- The unit-square boundary `borderSet` is a rational polyhedron in `[0, 1]^2`. -/
theorem isRationalPolyhedronCube_borderSet : IsRationalPolyhedronCube 2 borderSet :=
  borderTerm_oneset ▸ borderTerm.isRationalPolyhedronCube_oneset

/-- Ambient dimension `4(i + 1)` of the `i`-th squared spiral `mathscr{P}_i`. -/
def spiralDim (i : ℕ) : ℕ := 4 * (i + 1)

/-- Parametrization `t ↦ (clamp₀₁(t - m))_{m < 4(i+1)}` of the `i`-th squared spiral. -/
noncomputable def spiralCurve (i : ℕ) (t : ℝ) : Fin (spiralDim i) → unitInterval :=
  fun m ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (t - (m.1 : ℝ))

private lemma continuous_spiralCurve (i : ℕ) : Continuous (spiralCurve i) :=
  continuous_pi fun _ ↦ (continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp
    (continuous_id.sub continuous_const)

/-- The `i`-th squared spiral polyhedron `mathscr{P}_i ⊆ [0, 1]^{4(i+1)}`. -/
noncomputable def spiralSet (i : ℕ) : Set (Fin (spiralDim i) → unitInterval) :=
  Set.range fun t : Set.Icc (0 : ℝ) (spiralDim i) ↦ spiralCurve i t.1

/-- The origin `0` belongs to `spiralSet i` (at `t = 0`). -/
theorem zero_mem_spiralSet (i : ℕ) : (0 : Fin (spiralDim i) → unitInterval) ∈ spiralSet i := by
  refine ⟨⟨0, le_rfl, Nat.cast_nonneg _⟩, funext fun m ↦ Subtype.ext ?_⟩
  change (clampUnit (0 - (m.1 : ℝ)) : ℝ) = ((0 : unitInterval) : ℝ)
  rw [coe_clampUnit_le0 (by linarith [Nat.cast_nonneg (α := ℝ) m.1])]; rfl

private lemma sum_fin_sub {M : ℕ} (f : ℕ → ℝ) :
    ∑ m : Fin M, (f m.1 - f (m.1 + 1)) = f 0 - f M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Fin.sum_univ_castSucc, Fin.val_last]; simp_rw [Fin.val_castSucc, ih]; ring

private lemma sum_spiralCurve {M : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ (M : ℝ)) :
    ∑ m : Fin M, (clampUnit (t - (m.1 : ℝ)) : ℝ) = t := by
  have hclamp (u : ℝ) : (clampUnit u : ℝ) = max 0 u - max 0 (u - 1) := by
    rw [coe_clampUnit]
    rcases le_total u 0 with h0 | h0 <;> rcases le_total u 1 with h1 | h1
    · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0,
        max_eq_left (by linarith : u - 1 ≤ 0), sub_zero]
    · linarith
    · rw [min_eq_right h1, max_eq_right h0, max_eq_left (by linarith : u - 1 ≤ 0), sub_zero]
    · rw [min_eq_left h1, max_eq_right zero_le_one, max_eq_right (zero_le_one.trans h1),
        max_eq_right (by linarith : 0 ≤ u - 1)]; ring
  have hterm (m : Fin M) : (clampUnit (t - (m.1 : ℝ)) : ℝ) =
      max 0 (t - (m.1 : ℝ)) - max 0 (t - ((m.1 + 1 : ℕ) : ℝ)) := by
    rw [hclamp]; push_cast; ring_nf
  simp_rw [hterm]
  rw [sum_fin_sub (fun k ↦ max 0 (t - (k : ℝ))), Nat.cast_zero, sub_zero, max_eq_right ht0,
    max_eq_left (sub_nonpos.mpr htM), sub_zero]

/-- Each squared spiral `spiralSet i` is a `ℤ`-retract of `[0, 1]^{4(i+1)}`. -/
theorem isZRetract_spiralSet (i : ℕ) : IsZRetract (spiralSet i) := by
  let M := spiralDim i
  let η : ZMap M M := ⟨fun m ↦ McNaughtonFun.ofSharp ⟨-(m.1 : ℤ), fun _ ↦ 1⟩⟩
  let sumX (x : Fin M → unitInterval) : ℝ := ∑ j : Fin M, (x j : ℝ)
  have hsum_mem (x : Fin M → unitInterval) : sumX x ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
    ⟨Finset.sum_nonneg fun j _ ↦ (x j).2.1,
      (Finset.sum_le_sum fun j _ ↦ (x j).2.2).trans_eq (by simp)⟩
  have hη_eq (x : Fin M → unitInterval) : η x = spiralCurve i (sumX x) := funext fun m ↦ by
    apply Subtype.ext; dsimp only [η, ZMap.coe_apply]
    change ((McNaughtonFun.ofSharp ⟨-(m.1 : ℤ), fun _ ↦ 1⟩ x : unitInterval) : ℝ) =
      (clampUnit (sumX x - (m.1 : ℝ)) : ℝ)
    rw [McNaughtonFun.coe_ofSharp_apply, IntAffineForm.sharp_apply, IntAffineForm.evalReal_def,
      coe_clampUnit]
    have hlin : ((-(m.1 : ℤ) : ℤ) : ℝ) + ∑ j : Fin M, ((1 : ℤ) : ℝ) * (x j : ℝ) =
        sumX x - (m.1 : ℝ) := by simp [sumX, sub_eq_add_neg, add_comm]
    rw [hlin]
  have hη_fix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (M : ℝ)) :
      η (spiralCurve i t) = spiralCurve i t := by
    rw [hη_eq]; congr 1; exact sum_spiralCurve ht.1 ht.2
  refine ⟨η, fun x ↦ by rw [hη_eq x, hη_fix (hsum_mem x)], ?_⟩
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨⟨sumX y, hsum_mem y⟩, (hη_eq y).symm⟩,
    fun ⟨t, ht⟩ ↦ ht ▸ ⟨spiralCurve i t.1, hη_fix t.2⟩⟩

/-- Each squared spiral `spiralSet i` is a rational polyhedron in `[0, 1]^{4(i+1)}`. -/
theorem isRationalPolyhedronCube_spiralSet (i : ℕ) :
    IsRationalPolyhedronCube (spiralDim i) (spiralSet i) :=
  isRationalPolyhedronCube_of_isZRetract (isZRetract_spiralSet i)

/-- Each quotient MV-algebra `Free(4(i+1)) / mathscr{P}_i` is projective. -/
theorem isProjectiveMV_spiralQuotient (i : ℕ) :
    MVAlgebra.IsProjectiveMV (freeQuotient (spiralDim i) (spiralSet i)) :=
  MVAlgebra.FreeMVAlgebra.isProjectiveMV_polyQuotient_of_isZRetract (isZRetract_spiralSet i)

end BorderAndSpirals

section BorderLoopAndMorphisms

open McNaughton

/-- Period-4 piecewise-linear traversal `ℝ → ℬ` around the boundary of `[0, 1]^2`. -/
noncomputable def borderLoop (t : ℝ) : Fin 2 → unitInterval :=
  let s := 4 * Int.fract (t / 4)
  fun j ↦ if j = 0 then min (Set.projIcc 0 1 zero_le_one s) (Set.projIcc 0 1 zero_le_one (3 - s))
    else min (Set.projIcc 0 1 zero_le_one (s - 1)) (Set.projIcc 0 1 zero_le_one (4 - s))

private lemma borderLoop_add_four_mul (t : ℝ) (k : ℤ) :
    borderLoop (t + 4 * (k : ℝ)) = borderLoop t := by
  have hdiv : (t + 4 * (k : ℝ)) / 4 = t / 4 + k := by ring
  have hfr : Int.fract ((t + 4 * (k : ℝ)) / 4) = Int.fract (t / 4) := by
    rw [hdiv, Int.fract_add_intCast]
  dsimp only [borderLoop]; rw [hfr]

private lemma borderLoop_decomp (t : ℝ) :
    0 ≤ 4 * Int.fract (t / 4) ∧ 4 * Int.fract (t / 4) < 4 ∧
      t = 4 * Int.fract (t / 4) + 4 * (⌊t / 4⌋ : ℝ) :=
  ⟨mul_nonneg (by norm_num) (Int.fract_nonneg _), by linarith [Int.fract_lt_one (t / 4)],
    by linarith [Int.fract_add_floor (t / 4)]⟩

private lemma borderLoop_of_mem_Ico {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s < 4) :
    borderLoop s = fun j ↦
      if j = 0 then min (clampUnit s) (clampUnit (3 - s))
      else min (clampUnit (s - 1)) (clampUnit (4 - s)) := by
  have hfr : Int.fract (s / 4) = s / 4 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have hmul : 4 * (s / 4) = s := by ring
  dsimp only [borderLoop]; rw [hfr, hmul]; rfl

private lemma borderLoop_eval {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u < 4) :
    (u ≤ 1 → ((borderLoop u 0 : unitInterval) : ℝ) = u ∧
      ((borderLoop u 1 : unitInterval) : ℝ) = 0) ∧
    (1 ≤ u → u ≤ 2 → ((borderLoop u 0 : unitInterval) : ℝ) = 1 ∧
      ((borderLoop u 1 : unitInterval) : ℝ) = u - 1) ∧
    (2 ≤ u → u ≤ 3 → ((borderLoop u 0 : unitInterval) : ℝ) = 3 - u ∧
      ((borderLoop u 1 : unitInterval) : ℝ) = 1) ∧
    (3 ≤ u → ((borderLoop u 0 : unitInterval) : ℝ) = 0 ∧
      ((borderLoop u 1 : unitInterval) : ℝ) = 4 - u) := by
  rw [borderLoop_of_mem_Ico hu0 hu4]; dsimp only
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, coe_min_unitInterval]
  refine ⟨fun hu1 ↦ ?_, fun hu1 hu2 ↦ ?_, fun hu2 hu3 ↦ ?_, fun hu3 ↦ ?_⟩
  · rw [coe_clampUnit_mem hu0 hu1, coe_clampUnit_ge1 (by linarith),
      coe_clampUnit_le0 (by linarith), coe_clampUnit_ge1 (by linarith)]
    exact ⟨min_eq_left hu1, min_eq_left zero_le_one⟩
  · rw [coe_clampUnit_ge1 hu1, coe_clampUnit_ge1 (by linarith),
      coe_clampUnit_mem (by linarith) (by linarith), coe_clampUnit_ge1 (by linarith)]
    exact ⟨min_self 1, min_eq_left (by linarith)⟩
  · rw [coe_clampUnit_ge1 (by linarith), coe_clampUnit_mem (by linarith) (by linarith),
      coe_clampUnit_ge1 (by linarith), coe_clampUnit_ge1 (by linarith)]
    exact ⟨min_eq_right (by linarith), min_self 1⟩
  · rw [coe_clampUnit_ge1 (by linarith), coe_clampUnit_le0 (by linarith),
      coe_clampUnit_ge1 (by linarith), coe_clampUnit_mem (by linarith) (by linarith)]
    exact ⟨min_eq_right zero_le_one, min_eq_right (by linarith)⟩

private lemma borderLoop_mem_borderSet (t : ℝ) : borderLoop t ∈ borderSet := by
  obtain ⟨hs0, hs4, ht⟩ := borderLoop_decomp t; set s := 4 * Int.fract (t / 4)
  rw [ht, borderLoop_add_four_mul]; obtain ⟨h01, h12, h23, h34⟩ := borderLoop_eval hs0 hs4
  change (borderLoop s) 0 = MVAlgebra.mvZero ∨ (borderLoop s) 0 = MVAlgebra.mvOne ∨
    (borderLoop s) 1 = MVAlgebra.mvZero ∨ (borderLoop s) 1 = MVAlgebra.mvOne
  rcases le_total s 1 with hs1 | hs1
  · exact .inr (.inr (.inl (Subtype.ext (h01 hs1).2)))
  · rcases le_total s 2 with hs2 | hs2
    · exact .inr (.inl (Subtype.ext ((h12 hs1 hs2).1.trans coe_mvOne_icc.symm)))
    · rcases le_total s 3 with hs3 | hs3
      · exact .inr (.inr (.inr (Subtype.ext ((h23 hs2 hs3).2.trans coe_mvOne_icc.symm))))
      · exact .inl (Subtype.ext (h34 hs3).1)

private def rotCCW (p : Fin 2 → unitInterval) : Fin 2 → unitInterval :=
  fun j ↦ if j = 0 then MVAlgebra.mvNeg (p 1) else p 0

private lemma borderLoop_add_one (t : ℝ) : borderLoop (t + 1) = rotCCW (borderLoop t) := by
  obtain ⟨hs0, hs4, ht⟩ := borderLoop_decomp t; set s := 4 * Int.fract (t / 4); set k := ⌊t / 4⌋
  have hb0 : borderLoop t = borderLoop s := by conv_lhs => rw [ht, borderLoop_add_four_mul]
  have hb1 : borderLoop (t + 1) = borderLoop (s + 1) := by
    have ht1 : t + 1 = (s + 1) + 4 * (k : ℝ) := by linarith
    rw [ht1, borderLoop_add_four_mul]
  rw [hb0, hb1]
  rcases lt_or_ge s 3 with hs3 | hs3
  · rw [borderLoop_of_mem_Ico (by linarith) (by linarith), borderLoop_of_mem_Ico hs0 hs4]
    funext j; fin_cases j <;> apply Subtype.ext <;> dsimp only [rotCCW] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, coe_mvNeg_icc,
        coe_min_unitInterval]
    · rw [coe_clampUnit_ge1 (by linarith : 1 ≤ s + 1), min_eq_right (clampUnit _).2.2,
        coe_clampUnit_ge1 (by linarith : 1 ≤ 4 - s), min_eq_left (clampUnit _).2.2,
        ← coe_clampUnit_oneSub]
      exact congrArg (fun u : ℝ ↦ (clampUnit u : ℝ)) (by ring)
    · have h1 : s + 1 - 1 = s := by ring
      have h2 : 4 - (s + 1) = 3 - s := by ring
      rw [h1, h2]
  · have hwrap : s + 1 = (s - 3) + 4 * ((1 : ℤ) : ℝ) := by ring
    rw [hwrap, borderLoop_add_four_mul, borderLoop_of_mem_Ico (by linarith) (by linarith),
      borderLoop_of_mem_Ico hs0 hs4]
    funext j; fin_cases j <;> apply Subtype.ext <;> dsimp only [rotCCW] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, coe_mvNeg_icc,
        coe_min_unitInterval]
    · rw [coe_clampUnit_mem (by linarith) (by linarith), coe_clampUnit_ge1 (by linarith),
        coe_clampUnit_ge1 (by linarith), coe_clampUnit_mem (by linarith) (by linarith),
        min_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · rw [coe_clampUnit_le0 (by linarith : s - 3 - 1 ≤ 0), min_eq_left (clampUnit _).2.1,
        coe_clampUnit_le0 (by linarith : 3 - s ≤ 0), min_eq_right (clampUnit _).2.1]

private def cubeDist (p q : Fin 2 → unitInterval) : ℝ :=
  max |(p 0 : ℝ) - (q 0 : ℝ)| |(p 1 : ℝ) - (q 1 : ℝ)|

private lemma cubeDist_comm (p q : Fin 2 → unitInterval) : cubeDist p q = cubeDist q p := by
  simp only [cubeDist, abs_sub_comm]

private lemma cubeDist_rotCCW (p q : Fin 2 → unitInterval) :
    cubeDist (rotCCW p) (rotCCW q) = cubeDist p q := by
  dsimp only [cubeDist, rotCCW]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero, coe_mvNeg_icc]
  have hsub : (1 - (p 1 : ℝ)) - (1 - (q 1 : ℝ)) = -((p 1 : ℝ) - (q 1 : ℝ)) := by ring
  rw [hsub, abs_neg, max_comm]

private lemma cubeDist_borderLoop_add_int (a b : ℝ) (k : ℤ) :
    cubeDist (borderLoop (a + (k : ℝ))) (borderLoop (b + (k : ℝ))) =
      cubeDist (borderLoop a) (borderLoop b) := by
  have hstep (u v : ℝ) : cubeDist (borderLoop (u + 1)) (borderLoop (v + 1)) =
      cubeDist (borderLoop u) (borderLoop v) := by
    rw [borderLoop_add_one, borderLoop_add_one, cubeDist_rotCCW]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast at ih ⊢; rw [← add_assoc, ← add_assoc, hstep, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have ha1 : a + (-↑n - 1) + 1 = a + -↑n := by ring
    have hb1 : b + (-↑n - 1) + 1 = b + -↑n := by ring
    rw [← hstep (a + (-↑n - 1)) (b + (-↑n - 1)), ha1, hb1, ih]

private lemma abs_sub_le_two_mul_cubeDist_borderLoop {b₁ b₂ : ℝ} (hb : |b₁ - b₂| ≤ 2) :
    |b₁ - b₂| ≤ 2 * cubeDist (borderLoop b₁) (borderLoop b₂) := by
  let k : ℤ := ⌊b₁⌋; let a : ℝ := b₁ - (k : ℝ); let b : ℝ := b₂ - (k : ℝ)
  have ha0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le b₁)
  have ha1 : a < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one b₁)
  have hab : |a - b| ≤ 2 := by simpa [a, b] using hb
  have hshift : cubeDist (borderLoop a) (borderLoop b) =
      cubeDist (borderLoop b₁) (borderLoop b₂) := by
    simpa [a, b, sub_eq_add_neg] using cubeDist_borderLoop_add_int b₁ b₂ (-k)
  have hsub_eq : |b₁ - b₂| = |a - b| := by simp [a, b]
  rw [hsub_eq, ← hshift]; obtain ⟨ha_c0, ha_c1⟩ := (borderLoop_eval ha0 (by linarith)).1 ha1.le
  dsimp only [cubeDist]; rw [ha_c0, ha_c1]
  have hb_lo : -2 ≤ b := by linarith [(abs_le.mp hab).2]
  have hb_hi : b < 3 := by linarith [(abs_le.mp hab).1]
  rcases lt_or_ge b 0 with hb0 | hb0
  · rw [(borderLoop_add_four_mul b 1).symm]; simp only [Int.cast_one, mul_one]
    rcases le_total b (-1) with hbm1 | hbm1
    · rw [(borderLoop_eval (u := b + 4) (by linarith) (by linarith)).2.2.1
        (by linarith) (by linarith) |>.2]
      linarith [le_max_of_le_right (b := |a - ((borderLoop (b + 4) 0 : unitInterval) : ℝ)|)
        (by norm_num : (1 : ℝ) ≤ |0 - 1|), abs_le.mp hab]
    · obtain ⟨hc0, hc1⟩ := (borderLoop_eval (u := b + 4) (by linarith) (by linarith)).2.2.2
        (by linarith)
      have h4 : 4 - (b + 4) = -b := by ring
      have h0b : |0 - -b| = -b := by rw [zero_sub, abs_neg]; exact abs_of_nonneg (by linarith)
      rw [hc0, hc1, h4, sub_zero, abs_of_nonneg (by linarith), abs_of_nonneg ha0, h0b]
      linarith [le_max_left a (-b), le_max_right a (-b)]
  · obtain ⟨h01, h12, h23, _⟩ := borderLoop_eval hb0 (by linarith)
    rcases le_total b 1 with hb1 | hb1
    · rw [(h01 hb1).1]
      linarith [abs_nonneg (a - b), le_max_left |a - b| |0 - ((borderLoop b 1 : unitInterval) : ℝ)|]
    · rcases le_total b 2 with hb2 | hb2
      · obtain ⟨hc0, hc1⟩ := h12 hb1 hb2
        have hab_eq : |a - b| = b - a := by rw [abs_of_nonpos (by linarith)]; ring
        have ha_abs : |a - 1| = 1 - a := by rw [abs_of_nonpos (by linarith)]; ring
        have hb_abs : |0 - (b - 1)| = b - 1 := by
          rw [zero_sub, abs_neg]; exact abs_of_nonneg (by linarith)
        rw [hc0, hc1, hab_eq, ha_abs, hb_abs]
        linarith [le_max_left (1 - a) (b - 1), le_max_right (1 - a) (b - 1)]
      · rw [(h23 hb2 hb_hi.le).2]
        linarith [le_max_of_le_right (b := |a - ((borderLoop b 0 : unitInterval) : ℝ)|)
          (by norm_num : (1 : ℝ) ≤ |0 - 1|), abs_le.mp hab]

private lemma borderLoop_eq_iff (a b : ℝ) :
    borderLoop a = borderLoop b ↔ ∃ k : ℤ, a - b = 4 * (k : ℝ) := by
  constructor
  · intro hab
    obtain ⟨hsa0, hsa4, ha⟩ := borderLoop_decomp a; obtain ⟨hsb0, hsb4, hb⟩ := borderLoop_decomp b
    set sa := 4 * Int.fract (a / 4); set sb := 4 * Int.fract (b / 4)
    have hloop : borderLoop sa = borderLoop sb := by
      rw [← borderLoop_add_four_mul sa ⌊a / 4⌋, ← ha, hab, hb, borderLoop_add_four_mul]
    have hinj (x y : ℝ) (hx0 : 0 ≤ x) (hx4 : x < 4) (hy0 : 0 ≤ y) (hy4 : y < 4)
        (hxy : x ≤ y) (hl : borderLoop x = borderLoop y) : x = y := by
      rcases le_or_gt (y - x) 2 with h2 | h2
      · have hd0 : cubeDist (borderLoop x) (borderLoop y) = 0 := by rw [hl]; simp [cubeDist]
        have hab2 : |x - y| ≤ 2 := by rw [abs_of_nonpos (by linarith)]; linarith
        have hle := abs_sub_le_two_mul_cubeDist_borderLoop hab2
        rw [hd0, mul_zero] at hle; exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      · have hx4_eq : x + 4 = x + 4 * ((1 : ℤ) : ℝ) := by ring
        have hloop4 : borderLoop (x + 4) = borderLoop y := by
          rw [hx4_eq, borderLoop_add_four_mul, hl]
        have hd0 : cubeDist (borderLoop (x + 4)) (borderLoop y) = 0 := by
          rw [hloop4]; simp [cubeDist]
        have hab2 : |(x + 4) - y| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
        have hle := abs_sub_le_two_mul_cubeDist_borderLoop hab2
        rw [hd0, mul_zero] at hle; linarith [sub_eq_zero.mp (abs_nonpos_iff.mp hle)]
    have hs_eq : sa = sb := (le_total sa sb).elim
      (fun h ↦ hinj sa sb hsa0 hsa4 hsb0 hsb4 h hloop)
      (fun h ↦ (hinj sb sa hsb0 hsb4 hsa0 hsa4 h hloop.symm).symm)
    exact ⟨⌊a / 4⌋ - ⌊b / 4⌋, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩; have ha : a = b + 4 * (k : ℝ) := by linarith
    rw [ha, borderLoop_add_four_mul]

private lemma foldr_mvAdd_eq_zero {A α : Type*} [MVAlgebra A] (l : List α) (f : α → A)
    (h : ∀ r ∈ l, f r = MVAlgebra.mvZero) :
    l.foldr (fun r acc ↦ MVAlgebra.mvAdd (f r) acc) MVAlgebra.mvZero = MVAlgebra.mvZero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, h a List.mem_cons_self,
      ih fun r hr ↦ h r (List.mem_cons_of_mem _ hr), MVAlgebra.mvAdd_zero]

private lemma foldr_mvAdd_eq_single {A α : Type*} [MVAlgebra A] (l : List α) (f : α → A)
    (r₀ : α) (hr₀ : r₀ ∈ l) (hnd : l.Nodup) (h : ∀ r ∈ l, r ≠ r₀ → f r = MVAlgebra.mvZero) :
    l.foldr (fun r acc ↦ MVAlgebra.mvAdd (f r) acc) MVAlgebra.mvZero = f r₀ := by
  induction l with
  | nil => exact absurd hr₀ List.not_mem_nil
  | cons a l ih =>
    rw [List.foldr_cons]; obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.mp hnd
    rcases eq_or_ne a r₀ with rfl | hne
    · rw [foldr_mvAdd_eq_zero l f fun r hr ↦
        h r (List.mem_cons_of_mem _ hr) fun heq ↦ ha_not (heq ▸ hr), MVAlgebra.mvAdd_zero]
    · rw [h a List.mem_cons_self hne, ih ((List.mem_cons.mp hr₀).resolve_left hne.symm) hl_nd
        fun r hr hr' ↦ h r (List.mem_cons_of_mem _ hr) hr', MVAlgebra.zero_mvAdd]

private lemma foldr_mvAdd_eval {m : ℕ} {α : Type*} (l : List α) (f : α → McNaughtonFun m)
    (x : Fin m → unitInterval) :
    (l.foldr (fun r acc ↦ MVAlgebra.mvAdd (f r) acc) MVAlgebra.mvZero) x =
      l.foldr (fun r acc ↦ MVAlgebra.mvAdd (f r x) acc) MVAlgebra.mvZero := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, McNaughtonFun.mvAdd_apply, ih]

/-- Spiral projection `ℤ`-map `spiralProjZMap i : [0, 1]^{4(i+1)} → [0, 1]^2`. -/
def spiralProjZMap (i : ℕ) : ZMap (spiralDim i) 2 where
  coords j :=
    if j = 0 then
      (List.finRange (i + 1)).foldr (fun r acc ↦
        MVAlgebra.mvAdd (MVAlgebra.mvSub (McNaughtonFun.proj ⟨4 * r.1, by dsimp [spiralDim]; omega⟩)
          (McNaughtonFun.proj ⟨4 * r.1 + 2, by dsimp [spiralDim]; omega⟩)) acc) MVAlgebra.mvZero
    else
      (List.finRange (i + 1)).foldr (fun r acc ↦
        MVAlgebra.mvAdd
          (MVAlgebra.mvSub (McNaughtonFun.proj ⟨4 * r.1 + 1, by dsimp [spiralDim]; omega⟩)
            (McNaughtonFun.proj ⟨4 * r.1 + 3, by dsimp [spiralDim]; omega⟩)) acc) MVAlgebra.mvZero

private lemma max_clamp_sub_two (u : ℝ) :
    max ((clampUnit u : ℝ) - (clampUnit (u - 2) : ℝ)) 0 =
      min (clampUnit u : ℝ) (clampUnit (3 - u) : ℝ) := by
  rcases le_total u 0 with h0 | h0
  · rw [coe_clampUnit_le0 h0, coe_clampUnit_le0 (by linarith),
      coe_clampUnit_ge1 (by linarith)]; norm_num
  · rcases le_total u 1 with h1 | h1
    · rw [coe_clampUnit_mem h0 h1, coe_clampUnit_le0 (by linarith),
        coe_clampUnit_ge1 (by linarith), sub_zero, max_eq_left h0, min_eq_left h1]
    · rcases le_total u 2 with h2 | h2
      · rw [coe_clampUnit_ge1 h1, coe_clampUnit_le0 (by linarith),
          coe_clampUnit_ge1 (by linarith)]; norm_num
      · rcases le_total u 3 with h3 | h3
        · rw [coe_clampUnit_ge1 (by linarith), coe_clampUnit_mem (by linarith) (by linarith),
            coe_clampUnit_mem (by linarith) (by linarith),
            max_eq_left (by linarith), min_eq_right (by linarith)]; ring
        · rw [coe_clampUnit_ge1 (by linarith), coe_clampUnit_ge1 (by linarith),
            coe_clampUnit_le0 (by linarith)]; norm_num

private lemma mvSub_clamp_zero_of_outside {a b : ℝ} (h : (a ≥ 1 ∧ b ≥ 1) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    MVAlgebra.mvSub (clampUnit a) (clampUnit b) = MVAlgebra.mvZero := by
  apply Subtype.ext; rw [coe_mvSub_icc, coe_mvZero_icc]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [coe_clampUnit_ge1 ha, coe_clampUnit_ge1 hb, sub_self, max_self]
  · rw [coe_clampUnit_le0 ha, coe_clampUnit_le0 hb, sub_self, max_self]

private lemma spiralProjZMap_spiralCurve (i : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ (spiralDim i : ℝ)) : spiralProjZMap i (spiralCurve i t) = borderLoop t := by
  obtain ⟨hs0, hs4, ht_eq⟩ := borderLoop_decomp t; set q := ⌊t / 4⌋; set s := 4 * Int.fract (t / 4)
  have hq0 : 0 ≤ q := Int.floor_nonneg.mpr (by linarith)
  have hterm_out (r : Fin (i + 1)) (hneq : (r.1 : ℤ) ≠ q) :
      MVAlgebra.mvSub (clampUnit (t - (4 * r.1 : ℕ)))
        (clampUnit (t - ((4 * r.1 + 2 : ℕ) : ℝ))) = MVAlgebra.mvZero ∧
      MVAlgebra.mvSub (clampUnit (t - ((4 * r.1 + 1 : ℕ) : ℝ)))
        (clampUnit (t - ((4 * r.1 + 3 : ℕ) : ℝ))) = MVAlgebra.mvZero := by
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · have h4 : ((4 * r.1 + 4 : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by
        exact_mod_cast (by omega : 4 * r.1 + 4 ≤ 4 * q)
      push_cast at h4
      exact ⟨mvSub_clamp_zero_of_outside (.inl ⟨by push_cast; linarith, by push_cast; linarith⟩),
        mvSub_clamp_zero_of_outside (.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
    · have h4 : 4 * (q : ℝ) + 4 ≤ (4 * r.1 : ℕ) := by
        exact_mod_cast (by omega : 4 * q + 4 ≤ (4 * r.1 : ℤ))
      push_cast at h4
      exact ⟨mvSub_clamp_zero_of_outside (.inr ⟨by push_cast; linarith, by push_cast; linarith⟩),
        mvSub_clamp_zero_of_outside (.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hq_top : q = (i + 1 : ℤ) := by
      have hdiv : (spiralDim i : ℝ) / 4 = ((i + 1 : ℕ) : ℝ) := by dsimp [spiralDim]; push_cast; ring
      dsimp only [q]; rw [hdiv]; exact Int.floor_natCast (i + 1)
    have hdim_eq : (spiralDim i : ℝ) = 0 + 4 * (((i + 1 : ℕ) : ℤ) : ℝ) := by
      dsimp [spiralDim]; push_cast; ring
    have hloop0 : borderLoop (spiralDim i : ℝ) = borderLoop 0 := by
      rw [hdim_eq, borderLoop_add_four_mul]
    have spiralCurve_apply (u : ℝ) (m : Fin (spiralDim i)) :
        spiralCurve i u m = clampUnit (u - (m.1 : ℝ)) := rfl
    rw [hloop0]; funext j; fin_cases j <;> apply Subtype.ext <;>
      dsimp only [spiralProjZMap, ZMap.coe_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero,
        foldr_mvAdd_eval, McNaughtonFun.mvSub_apply, McNaughtonFun.proj_apply, spiralCurve_apply]
    · rw [foldr_mvAdd_eq_zero _ _ fun r _ ↦ (hterm_out r (by omega)).1, coe_mvZero_icc,
        (borderLoop_eval (u := 0) le_rfl (by norm_num)).1 zero_le_one |>.1]
    · rw [foldr_mvAdd_eq_zero _ _ fun r _ ↦ (hterm_out r (by omega)).2, coe_mvZero_icc,
        (borderLoop_eval (u := 0) le_rfl (by norm_num)).1 zero_le_one |>.2]
  · have hq_lt : q < (i + 1 : ℤ) := by
      have hdim : (spiralDim i : ℝ) = 4 * ((i + 1 : ℕ) : ℝ) := by
        dsimp [spiralDim]; push_cast; ring
      exact_mod_cast (by linarith : (q : ℝ) < ((i + 1 : ℕ) : ℝ))
    let r₀ : Fin (i + 1) := ⟨q.toNat, by omega⟩
    have hr_ne {r : Fin (i + 1)} (hr : r ≠ r₀) : (r.1 : ℤ) ≠ q := fun heq ↦
      hr (Fin.ext (by change r.1 = q.toNat; omega))
    have hts : t - 4 * (r₀.1 : ℝ) = s := by
      have hrc : (r₀.1 : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq0
      linarith
    have spiralCurve_apply (u : ℝ) (m : Fin (spiralDim i)) :
        spiralCurve i u m = clampUnit (u - (m.1 : ℝ)) := rfl
    conv_rhs => rw [ht_eq, borderLoop_add_four_mul, borderLoop_of_mem_Ico hs0 hs4]
    funext j; fin_cases j <;> apply Subtype.ext <;>
      dsimp only [spiralProjZMap, ZMap.coe_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero,
        foldr_mvAdd_eval, McNaughtonFun.mvSub_apply, McNaughtonFun.proj_apply, spiralCurve_apply]
    · rw [foldr_mvAdd_eq_single _ _ r₀ (List.mem_finRange r₀) (List.nodup_finRange _)
        fun r _ hr ↦ (hterm_out r (hr_ne hr)).1,
        coe_mvSub_icc, coe_min_unitInterval]
      have ha : t - (4 * r₀.1 : ℕ) = s := by push_cast; linarith
      have hb : t - ((4 * r₀.1 + 2 : ℕ) : ℝ) = s - 2 := by push_cast; linarith
      rw [ha, hb]; exact max_clamp_sub_two s
    · rw [foldr_mvAdd_eq_single _ _ r₀ (List.mem_finRange r₀) (List.nodup_finRange _)
        fun r _ hr ↦ (hterm_out r (hr_ne hr)).2,
        coe_mvSub_icc, coe_min_unitInterval]
      have ha : t - ((4 * r₀.1 + 1 : ℕ) : ℝ) = s - 1 := by push_cast; linarith
      have hb : t - ((4 * r₀.1 + 3 : ℕ) : ℝ) = (s - 1) - 2 := by push_cast; linarith
      have hc : 3 - (s - 1) = 4 - s := by ring
      rw [ha, hb]; simpa only [hc] using max_clamp_sub_two (s - 1)

/-- Spiral projection `spiralProjZMap i` maps `spiralSet i` into `borderSet`. -/
theorem spiralProjZMap_mapsTo (i : ℕ) :
    ∀ x ∈ spiralSet i, spiralProjZMap i x ∈ borderSet := by
  rintro x ⟨t, rfl⟩
  rw [spiralProjZMap_spiralCurve i t.2.1 t.2.2]; exact borderLoop_mem_borderSet t.1

/-- Canonical MV-homomorphism `Free(n) → Free(m)` induced by `z : ZMap m n`. -/
noncomputable def zMapLiftHom {m n : ℕ} (z : ZMap m n) :
    MVHom (MVAlgebra.FreeMVAlgebra (Fin n)) (MVAlgebra.FreeMVAlgebra (Fin m)) :=
  MVAlgebra.FreeMVAlgebra.lift fun j ↦
    (MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun m).symm (z.coords j)

private lemma evalCube_zMapLiftHom {m n : ℕ} (z : ZMap m n)
    (f : MVAlgebra.FreeMVAlgebra (Fin n)) (x : Fin m → unitInterval) :
    MVAlgebra.FreeMVAlgebra.evalCube (zMapLiftHom z f) x =
      MVAlgebra.FreeMVAlgebra.evalCube f (z x) := by
  have hcomp : (MVAlgebra.FreeMVAlgebra.lift x).comp (zMapLiftHom z) =
      MVAlgebra.FreeMVAlgebra.lift (z x) := by
    refine MVAlgebra.FreeMVAlgebra.ext_hom fun j ↦ ?_
    rw [MVHom.comp_apply, zMapLiftHom, MVAlgebra.FreeMVAlgebra.lift_var,
      MVAlgebra.FreeMVAlgebra.lift_var]
    change MVAlgebra.FreeMVAlgebra.evalCube
      ((MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun m).symm (z.coords j)) x = z.coords j x
    rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply,
      ← MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun_apply,
      (MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun m).apply_symm_apply]
  exact DFunLike.congr_fun hcomp f

/-- Inclusion of `polyFilter Q` in the cokernel filter of `quotientMkHom ∘ zMapLiftHom z` when `z`
maps `P` into `Q`. -/
theorem polyFilter_le_coker_zMapLiftHom {m n : ℕ}
    {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (z : ZMap m n) (hz : ∀ x ∈ P, z x ∈ Q) :
    MVAlgebra.FreeMVAlgebra.polyFilter Q ≤ MVAlgebra.Filter.coker
      ((MVAlgebra.FreeMVAlgebra.polyFilter P).quotientMkHom.comp (zMapLiftHom z)) := by
  intro f hf
  rw [MVAlgebra.Filter.mem_coker, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply,
    (MVAlgebra.FreeMVAlgebra.polyFilter P).quotientMk_eq_one_iff,
    MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff]
  intro x hx; rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, evalCube_zMapLiftHom]
  exact (MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff.mp hf) (hz x hx)

/-- Contravariant quotient MV-homomorphism `Free(n)/Q → Free(m)/P` induced by `z : ZMap m n`
mapping `P` into `Q`. -/
noncomputable def zMapQuotientHom {m n : ℕ}
    {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (z : ZMap m n) (hz : ∀ x ∈ P, z x ∈ Q) :
    MVHom (freeQuotient n Q) (freeQuotient m P) :=
  (MVAlgebra.FreeMVAlgebra.polyFilter Q).quotientLift
    ((MVAlgebra.FreeMVAlgebra.polyFilter P).quotientMkHom.comp (zMapLiftHom z))
    (polyFilter_le_coker_zMapLiftHom z hz)

private lemma zMapQuotientHom_comp_eq {m₁ m₂ n : ℕ}
    {P₁ : Set (Fin m₁ → unitInterval)} {P₂ : Set (Fin m₂ → unitInterval)}
    {Q : Set (Fin n → unitInterval)}
    {z₁ : ZMap m₁ m₂} (hz₁ : ∀ x ∈ P₁, z₁ x ∈ P₂)
    {z₂ : ZMap m₂ n} (hz₂ : ∀ y ∈ P₂, z₂ y ∈ Q)
    {z : ZMap m₁ n} (hz : ∀ x ∈ P₁, z x ∈ Q) (hcomp : ∀ x ∈ P₁, z₂ (z₁ x) = z x) :
    (zMapQuotientHom z₁ hz₁).comp (zMapQuotientHom z₂ hz₂) = zMapQuotientHom z hz := by
  ext q; induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
  rw [MVHom.comp_apply]
  change (MVAlgebra.FreeMVAlgebra.polyFilter P₁).quotientMk (zMapLiftHom z₁ (zMapLiftHom z₂ f)) =
    (MVAlgebra.FreeMVAlgebra.polyFilter P₁).quotientMk (zMapLiftHom z f)
  rw [MVAlgebra.Filter.quotientMk_eq_iff, MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff,
    MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    (rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, MVAlgebra.FreeMVAlgebra.evalCube_def,
      MVAlgebra.FreeMVAlgebra.eval_mvImp, ← MVAlgebra.FreeMVAlgebra.evalCube_def,
      ← MVAlgebra.FreeMVAlgebra.evalCube_def, evalCube_zMapLiftHom, evalCube_zMapLiftHom,
      evalCube_zMapLiftHom, hcomp x hx, MVAlgebra.mvImp_self])

private lemma homUnitIntervalEquivPolyhedron_comp_zMapQuotientHom {m n : ℕ}
    {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (hP : IsRationalPolyhedronCube m P) (hQ : IsRationalPolyhedronCube n Q)
    {z : ZMap m n} (hz : ∀ x ∈ P, z x ∈ Q) (x : P) :
    MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron hQ
      (((MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron hP).symm x).comp
        (zMapQuotientHom z hz)) = ⟨z x.1, hz x.1 x.2⟩ := by
  apply Subtype.ext; funext j
  rw [MVAlgebra.FreeMVAlgebra.coe_homUnitIntervalEquivPolyhedron_apply, MVHom.comp_apply]
  change (MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron hP).symm x
    ((zMapQuotientHom z hz) ((MVAlgebra.FreeMVAlgebra.polyFilter Q).quotientMk
      (MVAlgebra.FreeMVAlgebra.var j))) = z x.1 j
  change (MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron hP).symm x
    ((MVAlgebra.FreeMVAlgebra.polyFilter P).quotientMk
      (zMapLiftHom z (MVAlgebra.FreeMVAlgebra.var j))) = z x.1 j
  rw [MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron_symm_apply_quotientMk,
    evalCube_zMapLiftHom, MVAlgebra.FreeMVAlgebra.evalCube_var]

/-- Canonical MV-homomorphism `h_i : Free(2) / ℬ → Free(4(i+1)) / mathscr{P}_i` induced by
the spiral projection `spiralProjZMap i`. -/
noncomputable def spiralProjHom (i : ℕ) :
    MVHom (freeQuotient 2 borderSet) (freeQuotient (spiralDim i) (spiralSet i)) :=
  zMapQuotientHom (spiralProjZMap i) (spiralProjZMap_mapsTo i)

/-- Zero-padding inclusion `ℤ`-map `spiralSet i → spiralSet (i + 1)`. -/
def spiralTransitionZMap (i : ℕ) : ZMap (spiralDim i) (spiralDim (i + 1)) where
  coords m :=
    if h : m.1 < spiralDim i then McNaughtonFun.proj ⟨m.1, h⟩ else MVAlgebra.mvZero

private lemma spiralTransitionZMap_spiralCurve (i : ℕ) {t : ℝ} (ht : t ≤ (spiralDim i : ℝ)) :
    spiralTransitionZMap i (spiralCurve i t) = spiralCurve (i + 1) t := by
  funext m; apply Subtype.ext
  change (spiralTransitionZMap i (spiralCurve i t) m : ℝ) = (clampUnit (t - (m.1 : ℝ)) : ℝ)
  dsimp only [spiralTransitionZMap, ZMap.coe_apply]
  split_ifs with hm
  · rfl
  · rw [McNaughtonFun.mvZero_apply, coe_mvZero_icc, coe_clampUnit_le0]
    have hle : (spiralDim i : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast le_of_not_gt hm
    linarith

/-- Transition inclusion `spiralTransitionZMap i` maps `spiralSet i` into `spiralSet (i + 1)`. -/
theorem spiralTransitionZMap_mapsTo (i : ℕ) :
    ∀ x ∈ spiralSet i, spiralTransitionZMap i x ∈ spiralSet (i + 1) := by
  rintro x ⟨t, rfl⟩; rw [spiralTransitionZMap_spiralCurve i t.2.2]
  exact ⟨⟨t.1, t.2.1, t.2.2.trans (by dsimp [spiralDim]; push_cast; linarith)⟩, rfl⟩

/-- Canonical transition homomorphism `p_{i+1} : Free(4(i+2))/mathscr{P}_{i+1} →
Free(4(i+1))/mathscr{P}_i`. -/
noncomputable def spiralTransitionHom (i : ℕ) :
    MVHom (freeQuotient (spiralDim (i + 1)) (spiralSet (i + 1)))
      (freeQuotient (spiralDim i) (spiralSet i)) :=
  zMapQuotientHom (spiralTransitionZMap i) (spiralTransitionZMap_mapsTo i)

/-- Compatibility `p_{i+1} ∘ h_{i+1} = h_i` between adjacent spiral projections. -/
theorem spiralTransitionHom_comp_spiralProjHom (i : ℕ) :
    (spiralTransitionHom i).comp (spiralProjHom (i + 1)) = spiralProjHom i := by
  refine zMapQuotientHom_comp_eq (spiralTransitionZMap_mapsTo i) (spiralProjZMap_mapsTo (i + 1))
    (spiralProjZMap_mapsTo i) ?_
  rintro x ⟨t, rfl⟩
  rw [spiralTransitionZMap_spiralCurve i t.2.2,
    spiralProjZMap_spiralCurve (i + 1) t.2.1
      (t.2.2.trans (by dsimp [spiralDim]; push_cast; linarith)),
    spiralProjZMap_spiralCurve i t.2.1 t.2.2]

end BorderLoopAndMorphisms

section NoBackwardHom

open McNaughton

/-- For `j < i`, there is no MV-homomorphism
`k : Free(4(j+1))/mathscr{P}_j → Free(4(i+1))/mathscr{P}_i` with `k ∘ h_j = h_i`. -/
theorem no_backward_hom_spiral (i j : ℕ) (hij : j < i) :
    ¬ ∃ k : MVHom (freeQuotient (spiralDim j) (spiralSet j))
      (freeQuotient (spiralDim i) (spiralSet i)),
      k.comp (spiralProjHom j) = spiralProjHom i := by
  rintro ⟨k, hk⟩
  choose f hf using fun m : Fin (spiralDim j) ↦
    (MVAlgebra.FreeMVAlgebra.polyFilter (spiralSet i)).quotientMk_surjective
      (k ((MVAlgebra.FreeMVAlgebra.polyFilter (spiralSet j)).quotientMk
        (MVAlgebra.FreeMVAlgebra.var m)))
  let g : ℝ → ℝ := fun t ↦ ∑ m : Fin (spiralDim j),
    ((MVAlgebra.FreeMVAlgebra.toMcNaughtonFun (spiralDim i) (f m) (spiralCurve i t) :
      unitInterval) : ℝ)
  have hg_cont : Continuous g := continuous_finsetSum _ fun m _ ↦
    continuous_subtype_val.comp ((MVAlgebra.FreeMVAlgebra.toMcNaughtonFun (spiralDim i)
      (f m)).continuous.comp (continuous_spiralCurve i))
  have hg_spec : ∀ t ∈ Set.Icc (0 : ℝ) (spiralDim i),
      g t ∈ Set.Icc (0 : ℝ) (spiralDim j) ∧ borderLoop (g t) = borderLoop t := by
    intro t ht
    let α := (MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
      (isRationalPolyhedronCube_spiralSet i)).symm ⟨spiralCurve i t, ⟨⟨t, ht⟩, rfl⟩⟩
    let y := MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
      (isRationalPolyhedronCube_spiralSet j) (α.comp k)
    have hy_coord (m : Fin (spiralDim j)) : ((y.1 m : unitInterval) : ℝ) =
        ((MVAlgebra.FreeMVAlgebra.toMcNaughtonFun (spiralDim i) (f m)
          (spiralCurve i t) : unitInterval) : ℝ) := by
      rw [MVAlgebra.FreeMVAlgebra.coe_homUnitIntervalEquivPolyhedron_apply, MVHom.comp_apply,
        ← hf m, MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron_symm_apply_quotientMk,
        MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply]
    obtain ⟨s, hs⟩ := y.2
    have hgt_eq : g t = s.1 := by
      dsimp only [g]; simp_rw [← hy_coord, ← hs]
      change ∑ m : Fin (spiralDim j), (clampUnit (s.1 - (m.1 : ℝ)) : ℝ) = s.1
      exact sum_spiralCurve s.2.1 s.2.2
    have hloop_eq : borderLoop (g t) = borderLoop t := by
      have hsy : spiralCurve j s.1 = y.1 := hs
      rw [hgt_eq, ← spiralProjZMap_spiralCurve j s.2.1 s.2.2, hsy]
      have h1 := homUnitIntervalEquivPolyhedron_comp_zMapQuotientHom
        (isRationalPolyhedronCube_spiralSet j) isRationalPolyhedronCube_borderSet
        (spiralProjZMap_mapsTo j) y
      have h2 := homUnitIntervalEquivPolyhedron_comp_zMapQuotientHom
        (isRationalPolyhedronCube_spiralSet i) isRationalPolyhedronCube_borderSet
        (spiralProjZMap_mapsTo i) ⟨spiralCurve i t, ⟨⟨t, ht⟩, rfl⟩⟩
      have hcomp_hom : (α.comp k).comp (spiralProjHom j) = α.comp (spiralProjHom i) := by
        rw [MVHom.comp_assoc, hk]
      have hy_rec : (MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
          (isRationalPolyhedronCube_spiralSet j)).symm y = α.comp k :=
        (MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
          (isRationalPolyhedronCube_spiralSet j)).symm_apply_apply (α.comp k)
      change MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
        isRationalPolyhedronCube_borderSet
        (((MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
          (isRationalPolyhedronCube_spiralSet j)).symm y).comp (spiralProjHom j)) =
        ⟨spiralProjZMap j y.1, _⟩ at h1
      change MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
        isRationalPolyhedronCube_borderSet (α.comp (spiralProjHom i)) =
        ⟨spiralProjZMap i (spiralCurve i t), _⟩ at h2
      rw [hy_rec, hcomp_hom] at h1
      have heq : spiralProjZMap j y.1 = spiralProjZMap i (spiralCurve i t) :=
        congrArg Subtype.val (h1.symm.trans h2)
      exact heq.trans (spiralProjZMap_spiralCurve i ht.1 ht.2)
    exact ⟨hgt_eq ▸ s.2, hloop_eq⟩
  let d : ℝ → ℝ := fun t ↦ (g t - t) / 4
  have hd_cont : Continuous d := (hg_cont.sub continuous_id).div_const 4
  have hd_int : ∀ t ∈ Set.Icc (0 : ℝ) (spiralDim i), ∃ n : ℤ, d t = (n : ℝ) := fun t ht ↦ by
    obtain ⟨n, hn⟩ := (borderLoop_eq_iff (g t) t).mp (hg_spec t ht).2
    exact ⟨n, by dsimp [d]; rw [hn]; ring⟩
  have hdim_i_nonneg : (0 : ℝ) ≤ (spiralDim i : ℝ) := Nat.cast_nonneg _
  have hd_const : ∀ t ∈ Set.Icc (0 : ℝ) (spiralDim i), d t = d 0 := by
    intro t ht; by_contra hne
    obtain ⟨n₀, hn₀⟩ := hd_int 0 ⟨le_rfl, hdim_i_nonneg⟩; obtain ⟨nt, hnt⟩ := hd_int t ht
    let mid : ℝ := ((min n₀ nt : ℤ) : ℝ) + 1 / 2
    have hmid_mem : mid ∈ Set.Icc (min (d 0) (d t)) (max (d 0) (d t)) := by
      have hne_int : n₀ ≠ nt := fun h ↦ hne (by rw [hnt, hn₀, h])
      have hgap : ((min n₀ nt : ℤ) : ℝ) + 1 ≤ ((max n₀ nt : ℤ) : ℝ) := by
        exact_mod_cast (by omega : min n₀ nt + 1 ≤ max n₀ nt)
      rw [hn₀, hnt, ← Int.cast_min, ← Int.cast_max]
      exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hivt : Set.Icc (min (d 0) (d t)) (max (d 0) (d t)) ⊆ d '' Set.Icc 0 t := by
      rcases le_total (d 0) (d t) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact intermediate_value_Icc ht.1 hd_cont.continuousOn
      · rw [min_eq_right hle, max_eq_left hle]
        exact intermediate_value_Icc' ht.1 hd_cont.continuousOn
    obtain ⟨u, hu, hdu⟩ := hivt hmid_mem
    obtain ⟨nu, hnu⟩ := hd_int u ⟨hu.1, hu.2.trans ht.2⟩
    have hcontra : (2 * nu : ℤ) = 2 * min n₀ nt + 1 := by
      have hm : (nu : ℝ) = ((min n₀ nt : ℤ) : ℝ) + 1 / 2 := by rw [← hnu, hdu]
      exact_mod_cast (by linarith : (2 : ℝ) * (nu : ℝ) = 2 * ((min n₀ nt : ℤ) : ℝ) + 1)
    omega
  have h0_mem := (hg_spec 0 ⟨le_rfl, hdim_i_nonneg⟩).1
  have hi_mem := (hg_spec (spiralDim i) ⟨hdim_i_nonneg, le_rfl⟩).1
  have hdi := hd_const (spiralDim i) ⟨hdim_i_nonneg, le_rfl⟩; dsimp [d] at hdi
  have hle_nat : spiralDim i ≤ spiralDim j := by
    exact_mod_cast (by linarith [h0_mem.1, hi_mem.2] : (spiralDim i : ℝ) ≤ (spiralDim j : ℝ))
  dsimp [spiralDim] at hle_nat; omega

end NoBackwardHom

section FactorThroughSpiral

open McNaughton

private def termVars {α : Type*} : MVTerm α → List α
  | .var a => [a] | .zero => [] | .neg t => termVars t | .add t₁ t₂ => termVars t₁ ++ termVars t₂

private lemma exists_lift_fin_of_term {P : Type*} (vs : List P) (t : MVTerm P)
    (ht : ∀ p ∈ termVars t, p ∈ vs) :
    ∃ u : MVAlgebra.FreeMVAlgebra (Fin vs.length),
      MVAlgebra.FreeMVAlgebra.map (fun i : Fin vs.length ↦ vs[i.1]) u =
        MVAlgebra.FreeMVAlgebra.mk t := by
  induction t with
  | var a =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (ht a (by simp [termVars]))
    exact ⟨MVAlgebra.FreeMVAlgebra.var ⟨i, hi⟩, rfl⟩
  | zero => exact ⟨MVAlgebra.mvZero, rfl⟩
  | neg a ih => obtain ⟨u, hu⟩ := ih ht; exact ⟨MVAlgebra.mvNeg u, by simp [hu]⟩
  | add a b iha ihb =>
    obtain ⟨ua, hua⟩ := iha fun p hp ↦ ht p (by simp [termVars, hp])
    obtain ⟨ub, hub⟩ := ihb fun p hp ↦ ht p (by simp [termVars, hp])
    exact ⟨MVAlgebra.mvAdd ua ub, by simp [hua, hub]⟩

private lemma exists_borderLoop_eq_of_mem_borderSet {p : Fin 2 → unitInterval}
    (hp : p ∈ borderSet) : ∃ s ∈ Set.Ico (0 : ℝ) 4, borderLoop s = p := by
  rcases hp with h0 | h0 | h1 | h1
  · by_cases hp1 : p 1 = MVAlgebra.mvZero
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, funext fun j ↦ ?_⟩
      fin_cases j <;> apply Subtype.ext <;> dsimp
      · rw [(borderLoop_eval (u := 0) le_rfl (by norm_num)).1 zero_le_one |>.1, h0]; rfl
      · rw [(borderLoop_eval (u := 0) le_rfl (by norm_num)).1 zero_le_one |>.2, hp1]; rfl
    · have hpos : 0 < (p 1 : ℝ) := lt_of_le_of_ne (p 1).2.1 fun h ↦ hp1 (Subtype.ext h.symm)
      refine ⟨4 - (p 1 : ℝ), ⟨by linarith [(p 1).2.2], by linarith⟩, funext fun j ↦ ?_⟩
      fin_cases j <;> apply Subtype.ext <;> dsimp
      · rw [(borderLoop_eval (u := 4 - (p 1 : ℝ)) (by linarith [(p 1).2.2]) (by linarith)).2.2.2
          (by linarith [(p 1).2.2]) |>.1, h0]; rfl
      · rw [(borderLoop_eval (u := 4 - (p 1 : ℝ)) (by linarith [(p 1).2.2]) (by linarith)).2.2.2
          (by linarith [(p 1).2.2]) |>.2]; ring
  · refine ⟨1 + (p 1 : ℝ), ⟨by linarith [(p 1).2.1], by linarith [(p 1).2.2]⟩, funext fun j ↦ ?_⟩
    fin_cases j <;> apply Subtype.ext <;> dsimp
    · rw [(borderLoop_eval (u := 1 + (p 1 : ℝ)) (by linarith [(p 1).2.1])
        (by linarith [(p 1).2.2])).2.1 (by linarith [(p 1).2.1])
        (by linarith [(p 1).2.2]) |>.1, h0, coe_mvOne_icc]
    · rw [(borderLoop_eval (u := 1 + (p 1 : ℝ)) (by linarith [(p 1).2.1])
        (by linarith [(p 1).2.2])).2.1 (by linarith [(p 1).2.1])
        (by linarith [(p 1).2.2]) |>.2]; ring
  · refine ⟨(p 0 : ℝ), ⟨(p 0).2.1, by linarith [(p 0).2.2]⟩, funext fun j ↦ ?_⟩
    fin_cases j <;> apply Subtype.ext <;> dsimp
    · exact (borderLoop_eval (u := (p 0 : ℝ)) (p 0).2.1 (by linarith [(p 0).2.2])).1 (p 0).2.2 |>.1
    · rw [(borderLoop_eval (u := (p 0 : ℝ)) (p 0).2.1 (by linarith [(p 0).2.2])).1
        (p 0).2.2 |>.2, h1]; rfl
  · refine ⟨3 - (p 0 : ℝ), ⟨by linarith [(p 0).2.2], by linarith [(p 0).2.1]⟩, funext fun j ↦ ?_⟩
    fin_cases j <;> apply Subtype.ext <;> dsimp
    · rw [(borderLoop_eval (u := 3 - (p 0 : ℝ)) (by linarith [(p 0).2.2])
        (by linarith [(p 0).2.1])).2.2.1 (by linarith [(p 0).2.2])
        (by linarith [(p 0).2.1]) |>.1]; ring
    · rw [(borderLoop_eval (u := 3 - (p 0 : ℝ)) (by linarith [(p 0).2.2])
        (by linarith [(p 0).2.1])).2.2.1 (by linarith [(p 0).2.2])
        (by linarith [(p 0).2.1]) |>.2, h1, coe_mvOne_icc]

private lemma exists_borderLoop_step (b : ℝ) {p : Fin 2 → unitInterval}
    (hp : p ∈ borderSet) (hdist : cubeDist (borderLoop b) p < 1 / 4) :
    ∃ b' : ℝ, borderLoop b' = p ∧ |b' - b| < 1 / 2 := by
  obtain ⟨s₁, hs₁, hloop₁⟩ := exists_borderLoop_eq_of_mem_borderSet hp
  obtain ⟨hs0, hs4, hb⟩ := borderLoop_decomp b; set k := ⌊b / 4⌋; set s := 4 * Int.fract (b / 4)
  let b' : ℝ := if s₁ - s ≤ 2 then if -2 ≤ s₁ - s then s₁ + 4 * (k : ℝ)
    else s₁ + 4 * ((k + 1 : ℤ) : ℝ) else s₁ + 4 * ((k - 1 : ℤ) : ℝ)
  have hb'_loop : borderLoop b' = p := by
    dsimp only [b']; split_ifs <;> rw [borderLoop_add_four_mul, hloop₁]
  have hb'_le2 : |b' - b| ≤ 2 := by
    dsimp only [b']; rw [hb]; split_ifs with h1 h2
    · have hd : s₁ + 4 * (k : ℝ) - (s + 4 * (k : ℝ)) = s₁ - s := by ring
      rw [hd]; exact abs_le.mpr ⟨h2, h1⟩
    · push Not at h2
      have hd : s₁ + 4 * ((k + 1 : ℤ) : ℝ) - (s + 4 * (k : ℝ)) = s₁ - s + 4 := by push_cast; ring
      rw [hd]; exact abs_le.mpr ⟨by linarith [hs₁.1, hs4], by linarith⟩
    · push Not at h1
      have hd : s₁ + 4 * ((k - 1 : ℤ) : ℝ) - (s + 4 * (k : ℝ)) = s₁ - s - 4 := by push_cast; ring
      rw [hd]; exact abs_le.mpr ⟨by linarith, by linarith [hs₁.2, hs0]⟩
  have hle := abs_sub_le_two_mul_cubeDist_borderLoop hb'_le2
  rw [hb'_loop, cubeDist_comm] at hle; exact ⟨b', hb'_loop, by linarith⟩

private noncomputable def stepReal (b : ℝ) (p : Fin 2 → unitInterval) : ℝ := by
  classical exact if h : ∃ b' : ℝ, borderLoop b' = p ∧ |b' - b| < 1 / 2 then h.choose else b

private lemma stepReal_spec {b : ℝ} {p : Fin 2 → unitInterval} (hp : p ∈ borderSet)
    (hdist : cubeDist (borderLoop b) p < 1 / 4) :
    borderLoop (stepReal b p) = p ∧ |stepReal b p - b| < 1 / 2 := by
  have hex := exists_borderLoop_step b hp hdist
  dsimp only [stepReal]; split_ifs with h
  · exact h.choose_spec
  · exact absurd hex h

private lemma cubeDist_le_dist (p q : Fin 2 → unitInterval) : cubeDist p q ≤ dist p q :=
  max_le ((Subtype.dist_eq (p 0) (q 0)).symm.le.trans (dist_le_pi_dist p q 0))
    ((Subtype.dist_eq (p 1) (q 1)).symm.le.trans (dist_le_pi_dist p q 1))

private noncomputable def scalePt {m : ℕ} (t : ℝ) (x : Fin m → unitInterval) :
    Fin m → unitInterval := fun j ↦ clampUnit (t * (x j : ℝ))

private noncomputable def stepLiftSeq {m : ℕ} (z : ZMap m 2) (N : ℕ) (b₀ : ℝ)
    (x : Fin m → unitInterval) : ℕ → ℝ
  | 0 => b₀
  | k + 1 => stepReal (stepLiftSeq z N b₀ x k) (z (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x))

private lemma stepLiftSeq_spec {m : ℕ} (z : ZMap m 2) (hz_border : ∀ x, z x ∈ borderSet)
    {δ : ℝ} (hδ : ∀ a b : Fin m → unitInterval, dist a b < δ → dist (z a) (z b) < 1 / 4)
    {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ)) (hN_inv : 1 / (N : ℝ) < δ)
    {b₀ : ℝ} (hb₀ : borderLoop b₀ = z 0) (k : ℕ) (hk : k ≤ N) :
    (∀ x : Fin m → unitInterval,
      borderLoop (stepLiftSeq z N b₀ x k) = z (scalePt ((k : ℝ) / (N : ℝ)) x)) ∧
    Continuous (fun x ↦ stepLiftSeq z N b₀ x k) := by
  have hscale_cont (t : ℝ) : Continuous (scalePt (m := m) t) :=
    continuous_pi fun j ↦ continuous_projIcc.comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply j)))
  have hscale0 (x : Fin m → unitInterval) : scalePt 0 x = 0 := funext fun j ↦ Subtype.ext <| by
    change (clampUnit (0 * (x j : ℝ)) : ℝ) = ((0 : unitInterval) : ℝ)
    rw [zero_mul, coe_clampUnit_le0 le_rfl]; rfl
  have hscale_dist {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
      (x : Fin m → unitInterval) : dist (scalePt t₁ x) (scalePt t₂ x) ≤ |t₁ - t₂| := by
    refine (dist_pi_le_iff (abs_nonneg _)).mpr fun j ↦ ?_; rw [Subtype.dist_eq, Real.dist_eq]
    have hmul_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        (scalePt t x j : ℝ) = t * (x j : ℝ) := coe_clampUnit_mem (mul_nonneg ht.1 (x j).2.1)
      ((mul_le_mul_of_nonneg_right ht.2 (x j).2.1).trans (by linarith [(x j).2.2]))
    rw [hmul_le ht₁, hmul_le ht₂, ← sub_mul, abs_mul, abs_of_nonneg (x j).2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (x j).2.2
  induction k with
  | zero => exact ⟨fun x ↦ by simp [stepLiftSeq, hscale0, hb₀], continuous_const⟩
  | succ k ih =>
    obtain ⟨ih_loop, ih_cont⟩ := ih (Nat.le_of_succ_le hk)
    have hk1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hN_pos.le⟩
    have hk0 : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_succ_le hk) hN_pos.le⟩
    have hstep_ok (x : Fin m → unitInterval) :
        borderLoop (stepLiftSeq z N b₀ x (k + 1)) =
          z (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x) ∧
          |stepLiftSeq z N b₀ x (k + 1) - stepLiftSeq z N b₀ x k| < 1 / 2 := by
      have hsub_eq : (k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
        push_cast; ring
      have hdx : dist (scalePt ((k : ℝ) / (N : ℝ)) x)
          (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x) < δ := by
        refine lt_of_le_of_lt (hscale_dist hk0 hk1 x) ?_
        rwa [hsub_eq, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
      have hcd : cubeDist (borderLoop (stepLiftSeq z N b₀ x k))
          (z (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x)) < 1 / 4 := by
        rw [ih_loop x]; exact lt_of_le_of_lt (cubeDist_le_dist _ _) (hδ _ _ hdx)
      exact stepReal_spec (hz_border _) hcd
    refine ⟨fun x ↦ (hstep_ok x).1, Metric.continuous_iff.mpr fun x₀ ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuous_iff.mp ih_cont x₀ (1 / 2) (by norm_num)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuous_iff.mp
      (z.continuous.comp (hscale_cont _)) x₀ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
    have hx₁ : |stepLiftSeq z N b₀ x k - stepLiftSeq z N b₀ x₀ k| < 1 / 2 := by
      rw [← Real.dist_eq]; exact hδ₁_spec x (lt_of_lt_of_le hx (min_le_left _ _))
    have hx₂ : dist (z (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x))
        (z (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x₀)) < ε / 2 :=
      hδ₂_spec x (lt_of_lt_of_le hx (min_le_right _ _))
    have h32 : |stepLiftSeq z N b₀ x (k + 1) - stepLiftSeq z N b₀ x₀ (k + 1)| ≤ 2 := by
      have htri := (abs_sub_le (stepLiftSeq z N b₀ x (k + 1)) (stepLiftSeq z N b₀ x k)
        (stepLiftSeq z N b₀ x₀ (k + 1))).trans (add_le_add_right (abs_sub_le
          (stepLiftSeq z N b₀ x k) (stepLiftSeq z N b₀ x₀ k) (stepLiftSeq z N b₀ x₀ (k + 1))) _)
      rw [abs_sub_comm (stepLiftSeq z N b₀ x₀ k)] at htri
      linarith [(hstep_ok x).2, hx₁, (hstep_ok x₀).2]
    have hcd2 := abs_sub_le_two_mul_cubeDist_borderLoop h32
    rw [(hstep_ok x).1, (hstep_ok x₀).1] at hcd2; rw [Real.dist_eq]
    linarith [cubeDist_le_dist (z (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x))
      (z (scalePt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) x₀))]

private lemma clampUnit_sub_mem_constituents {m : ℕ} {H₀ H₁ : Finset (IntAffineForm m)}
    {z : ZMap m 2}
    (h₀ : ∀ x : Fin m → unitInterval, ∃ h ∈ H₀,
      ((z.coords 0 x : unitInterval) : ℝ) = h.evalReal (fun j ↦ (x j : ℝ)))
    (h₁ : ∀ x : Fin m → unitInterval, ∃ h ∈ H₁,
      ((z.coords 1 x : unitInterval) : ℝ) = h.evalReal (fun j ↦ (x j : ℝ)))
    {b : ℝ} (r : ℕ) (x : Fin m → unitInterval) (hbz : borderLoop b = z x) :
    ∃ h ∈ ({IntAffineForm.zero, IntAffineForm.one} ∪ H₀ ∪ H₁ ∪
        H₀.image IntAffineForm.oneSub ∪ H₁.image IntAffineForm.oneSub : Finset (IntAffineForm m)),
      (clampUnit (b - (r : ℝ)) : ℝ) = h.evalReal (fun j ↦ (x j : ℝ)) := by
  rcases le_or_gt (b - (r : ℝ)) 0 with hle0 | hgt0
  · exact ⟨IntAffineForm.zero, by simp, by rw [coe_clampUnit_le0 hle0, IntAffineForm.evalReal_zero]⟩
  · rcases le_or_gt 1 (b - (r : ℝ)) with hge1 | hlt1
    · exact ⟨IntAffineForm.one, by simp, by rw [coe_clampUnit_ge1 hge1, IntAffineForm.evalReal_one]⟩
    · have hu_eq : (clampUnit (b - (r : ℝ)) : ℝ) = b - (r : ℝ) :=
        coe_clampUnit_mem hgt0.le hlt1.le
      obtain ⟨hs0, hs4, hb_eq⟩ := borderLoop_decomp b
      set q := ⌊b / 4⌋; set s := 4 * Int.fract (b / 4)
      have hlo_q : 4 * q ≤ (r : ℤ) := by
        have hlt_int : 4 * q < (r : ℤ) + 1 := by exact_mod_cast (by linarith : (4 : ℝ) * q < r + 1)
        omega
      have hhi_q : (r : ℤ) < 4 * q + 4 := by exact_mod_cast (by linarith : (r : ℝ) < 4 * q + 4)
      have hloop_s : borderLoop s = z x := by rw [← hbz, hb_eq, borderLoop_add_four_mul]
      have hz0 : ((z.coords 0 x : unitInterval) : ℝ) = ((borderLoop s 0 : unitInterval) : ℝ) := by
        rw [hloop_s]; rfl
      have hz1 : ((z.coords 1 x : unitInterval) : ℝ) = ((borderLoop s 1 : unitInterval) : ℝ) := by
        rw [hloop_s]; rfl
      obtain ⟨h01, h12, h23, h34⟩ := borderLoop_eval hs0 hs4
      rcases (by omega : (r : ℤ) - 4 * q = 0 ∨ (r : ℤ) - 4 * q = 1 ∨
          (r : ℤ) - 4 * q = 2 ∨ (r : ℤ) - 4 * q = 3) with hd | hd | hd | hd
      · have hr_eq : (r : ℝ) = 4 * (q : ℝ) := by exact_mod_cast (by omega : (r : ℤ) = 4 * q)
        obtain ⟨h, hh, hev⟩ := h₀ x
        exact ⟨h, by simp [hh], by rw [hu_eq, ← hev, hz0, (h01 (by linarith)).1]; linarith⟩
      · have hr_eq : (r : ℝ) = 4 * (q : ℝ) + 1 := by
          exact_mod_cast (by omega : (r : ℤ) = 4 * q + 1)
        obtain ⟨h, hh, hev⟩ := h₁ x
        exact ⟨h, by simp [hh], by
          rw [hu_eq, ← hev, hz1, (h12 (by linarith) (by linarith)).2]; linarith⟩
      · have hr_eq : (r : ℝ) = 4 * (q : ℝ) + 2 := by
          exact_mod_cast (by omega : (r : ℤ) = 4 * q + 2)
        obtain ⟨h, hh, hev⟩ := h₀ x
        refine ⟨h.oneSub, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hh)), ?_⟩
        rw [IntAffineForm.evalReal_oneSub, ← hev, hz0, (h23 (by linarith) (by linarith)).1,
          hu_eq]; linarith
      · have hr_eq : (r : ℝ) = 4 * (q : ℝ) + 3 := by
          exact_mod_cast (by omega : (r : ℤ) = 4 * q + 3)
        obtain ⟨h, hh, hev⟩ := h₁ x
        refine ⟨h.oneSub, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh), ?_⟩
        rw [IntAffineForm.evalReal_oneSub, ← hev, hz1, (h34 (by linarith)).2, hu_eq]; linarith

private lemma factor_through_free_fin {P : Type*} [MVAlgebra P]
    (hP : MVAlgebra.IsProjectiveMV P) (g : MVHom (freeQuotient 2 borderSet) P) :
    ∃ (m : ℕ) (_ : 0 < m)
      (g₀ : MVHom (freeQuotient 2 borderSet) (MVAlgebra.FreeMVAlgebra (Fin m)))
      (q₀ : MVHom (MVAlgebra.FreeMVAlgebra (Fin m)) P)
      (u : Fin 2 → MVAlgebra.FreeMVAlgebra (Fin m)),
      q₀.comp g₀ = g ∧ borderTerm.eval u = MVAlgebra.mvOne ∧
        ∀ j : Fin 2, g₀ ((MVAlgebra.FreeMVAlgebra.polyFilter borderSet).quotientMk
          (MVAlgebra.FreeMVAlgebra.var j)) = u j := by
  classical
  let πP : MVHom (MVAlgebra.FreeMVAlgebra P) P := MVAlgebra.FreeMVAlgebra.lift _root_.id
  obtain ⟨σ, hσ⟩ := hP.lift_univ (MVHom.id P) πP fun p ↦ ⟨MVAlgebra.FreeMVAlgebra.var p, rfl⟩
  let F₂ := MVAlgebra.FreeMVAlgebra.polyFilter borderSet
  let eVar (j : Fin 2) : freeQuotient 2 borderSet := F₂.quotientMk (MVAlgebra.FreeMVAlgebra.var j)
  obtain ⟨t₀, ht₀⟩ := MVAlgebra.FreeMVAlgebra.mk_surjective P (σ (g (eVar 0)))
  obtain ⟨t₁, ht₁⟩ := MVAlgebra.FreeMVAlgebra.mk_surjective P (σ (g (eVar 1)))
  let raw : List P := (MVAlgebra.mvZero : P) :: termVars t₀ ++ termVars t₁
  let vs : List P := raw.dedup
  have hm_pos : 0 < vs.length := List.length_pos_of_ne_nil (by simp [vs, raw])
  let _ : Nonempty (Fin vs.length) := ⟨⟨0, hm_pos⟩⟩
  let valP : Fin vs.length → P := fun k ↦ vs[k.1]
  have hvalP_inj : Function.Injective valP := fun a b h ↦
    Fin.ext ((List.nodup_dedup raw).getElem_inj_iff.mp h)
  obtain ⟨u₀, hu₀⟩ := exists_lift_fin_of_term vs t₀ fun p hp ↦
    List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
  obtain ⟨u₁, hu₁⟩ := exists_lift_fin_of_term vs t₁ fun p hp ↦
    List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
  let u : Fin 2 → MVAlgebra.FreeMVAlgebra (Fin vs.length) := fun j ↦ if j = 0 then u₀ else u₁
  have hmap_u (j : Fin 2) : MVAlgebra.FreeMVAlgebra.map valP (u j) = σ (g (eVar j)) := by
    fin_cases j
    · exact hu₀.trans ht₀
    · exact hu₁.trans ht₁
  have heVar_one : borderTerm.eval eVar = MVAlgebra.mvOne := by
    have hfun : eVar = F₂.quotientMkHom ∘ MVAlgebra.FreeMVAlgebra.var := rfl
    rw [hfun, ← MVHom.map_eval, MVAlgebra.FreeMVAlgebra.eval_var_eq_mk,
      MVAlgebra.Filter.quotientMkHom_apply, F₂.quotientMk_eq_one_iff,
      MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff, ← borderTerm_oneset]; rfl
  have hmap_border : MVAlgebra.FreeMVAlgebra.map valP (borderTerm.eval u) =
      MVAlgebra.FreeMVAlgebra.map valP MVAlgebra.mvOne := by
    have hfun1 : (MVAlgebra.FreeMVAlgebra.map valP) ∘ u = (σ.comp g) ∘ eVar := funext hmap_u
    rw [MVHom.map_eval, (MVAlgebra.FreeMVAlgebra.map valP).map_mvOne, hfun1, ← MVHom.map_eval,
      heVar_one, MVHom.map_mvOne]
  have hmap_inj : Function.Injective (MVAlgebra.FreeMVAlgebra.map valP) := by
    have hlinv : Function.invFun valP ∘ valP = _root_.id :=
      funext (Function.leftInverse_invFun hvalP_inj)
    have hid : (MVAlgebra.FreeMVAlgebra.map (Function.invFun valP)).comp
        (MVAlgebra.FreeMVAlgebra.map valP) = MVHom.id _ := by
      rw [← MVAlgebra.FreeMVAlgebra.map_comp, hlinv, MVAlgebra.FreeMVAlgebra.map_id]
    intro x y hxy
    have hcon := congrArg (MVAlgebra.FreeMVAlgebra.map (Function.invFun valP)) hxy
    change ((MVAlgebra.FreeMVAlgebra.map (Function.invFun valP)).comp
      (MVAlgebra.FreeMVAlgebra.map valP)) x =
      ((MVAlgebra.FreeMVAlgebra.map (Function.invFun valP)).comp
        (MVAlgebra.FreeMVAlgebra.map valP)) y at hcon
    rwa [hid] at hcon
  have hu_border : borderTerm.eval u = MVAlgebra.mvOne := hmap_inj hmap_border
  have hcok : F₂ ≤ MVAlgebra.Filter.coker (MVAlgebra.FreeMVAlgebra.lift u) := by
    change MVAlgebra.FreeMVAlgebra.polyFilter borderSet ≤ _
    rw [MVAlgebra.FreeMVAlgebra.polyFilter_principal_eq_of_oneset
        ((MVTerm.oneset_def borderTerm).symm.trans borderTerm_oneset),
      MVAlgebra.Filter.principal_le_iff, MVAlgebra.Filter.mem_coker,
      MVAlgebra.FreeMVAlgebra.lift_mk]
    exact hu_border
  let g₀ := F₂.quotientLift (MVAlgebra.FreeMVAlgebra.lift u) hcok
  let q₀ : MVHom (MVAlgebra.FreeMVAlgebra (Fin vs.length)) P :=
    πP.comp (MVAlgebra.FreeMVAlgebra.map valP)
  have hcomp_mk : (q₀.comp g₀).comp F₂.quotientMkHom = g.comp F₂.quotientMkHom := by
    refine MVAlgebra.FreeMVAlgebra.ext_hom fun j ↦ ?_
    rw [MVHom.comp_apply, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply, MVHom.comp_apply]
    change q₀ (g₀ (eVar j)) = g (eVar j)
    rw [show g₀ (eVar j) = u j from F₂.quotientLift_quotientMk _ hcok _]
    change πP (MVAlgebra.FreeMVAlgebra.map valP (u j)) = g (eVar j)
    rw [hmap_u j, ← MVHom.comp_apply, hσ, MVHom.id_apply]
  refine ⟨vs.length, hm_pos, g₀, q₀, u, ?_, hu_border, fun j ↦
    F₂.quotientLift_quotientMk _ hcok _⟩
  ext q; induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
  exact DFunLike.congr_fun hcomp_mk f

universe u

/-- Every MV-homomorphism `g : Free(2)/ℬ → P` into a projective MV-algebra `P` factors through
`h_{i₀} : Free(2)/ℬ → Free(4(i₀+1))/mathscr{P}_{i₀}` for some `i₀ : ℕ`. -/
theorem exists_factor_of_isProjectiveMV {P : Type u} [MVAlgebra P]
    (hP : MVAlgebra.IsProjectiveMV P) (g : MVHom (freeQuotient 2 borderSet) P) :
    ∃ (i₀ : ℕ) (g' : MVHom (freeQuotient (spiralDim i₀) (spiralSet i₀)) P),
      g'.comp (spiralProjHom i₀) = g := by
  obtain ⟨m, _, g₀, q₀, u, hqg, hu_border, hg₀_var⟩ := factor_through_free_fin hP g
  let z : ZMap m 2 := ⟨fun j ↦ MVAlgebra.FreeMVAlgebra.toMcNaughtonFun m (u j)⟩
  have hz_border (x : Fin m → unitInterval) : z x ∈ borderSet := by
    rw [← borderTerm_oneset, MVTerm.mem_oneset_iff]
    have hzx : z x = fun j ↦ MVAlgebra.FreeMVAlgebra.evalCube (u j) x :=
      funext fun j ↦ MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply (u j) x
    have hfun : (fun j ↦ MVAlgebra.FreeMVAlgebra.evalCube (u j) x) =
        (MVAlgebra.FreeMVAlgebra.lift x) ∘ u := rfl
    rw [hzx, hfun, ← MVHom.map_eval, hu_border, MVHom.map_mvOne]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous z.continuous) (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨b₀, _, hb₀⟩ := exists_borderLoop_eq_of_mem_borderSet (hz_border 0)
  let bFun : (Fin m → unitInterval) → ℝ := fun x ↦ stepLiftSeq z (N + 1) b₀ x (N + 1)
  have hb_spec := stepLiftSeq_spec z hz_border hδ hN_pos (by exact_mod_cast hN) hb₀ (N + 1) le_rfl
  have hb_loop (x : Fin m → unitInterval) : borderLoop (bFun x) = z x := by
    have hloop := hb_spec.1 x
    have hdiv : ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 := div_self hN_pos.ne'
    have hsc : scalePt 1 x = x := funext fun j ↦ Subtype.ext <| by
      change (clampUnit (1 * (x j : ℝ)) : ℝ) = (x j : ℝ)
      rw [one_mul, coe_clampUnit_mem (x j).2.1 (x j).2.2]
    rwa [hdiv, hsc] at hloop
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨0, Set.mem_univ _⟩ hb_spec.2.continuousOn
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨0, Set.mem_univ _⟩ hb_spec.2.continuousOn
  let q : ℤ := ⌈-bFun x_min / 4⌉; let B : (Fin m → unitInterval) → ℝ := fun x ↦ bFun x + 4 * (q : ℝ)
  have hB_cont : Continuous B := hb_spec.2.add continuous_const
  let i₀ : ℕ := ⌈(bFun x_max + 4 * (q : ℝ)) / 4⌉₊
  have hB_mem (x : Fin m → unitInterval) : B x ∈ Set.Icc (0 : ℝ) (spiralDim i₀) := by
    have hq : -bFun x_min / 4 ≤ (q : ℝ) := Int.le_ceil _
    have hi : (bFun x_max + 4 * (q : ℝ)) / 4 ≤ (i₀ : ℝ) := Nat.le_ceil _
    have hm1 : bFun x_min ≤ bFun x := hx_min (Set.mem_univ x)
    have hm2 : bFun x ≤ bFun x_max := hx_max (Set.mem_univ x)
    have hdim : (spiralDim i₀ : ℝ) = 4 * ((i₀ : ℝ) + 1) := by dsimp [spiralDim]; push_cast; ring
    exact ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith⟩
  have hB_loop (x : Fin m → unitInterval) : borderLoop (B x) = z x := by
    dsimp only [B]; rw [borderLoop_add_four_mul, hb_loop x]
  obtain ⟨τ₀, ⟨H₀, -, _, hH₀⟩, hτ₀⟩ := (z.coords 0).isMcNaughton'
  obtain ⟨τ₁, ⟨H₁, -, _, hH₁⟩, hτ₁⟩ := (z.coords 1).isMcNaughton'
  have h₀ (x : Fin m → unitInterval) :
      ∃ h ∈ H₀, ((z.coords 0 x : unitInterval) : ℝ) = h.evalReal (fun j ↦ (x j : ℝ)) := by
    obtain ⟨h, hh, hev⟩ := hH₀ (fun j ↦ (x j : ℝ)) fun j ↦ (x j).2; exact ⟨h, hh, (hτ₀ x).trans hev⟩
  have h₁ (x : Fin m → unitInterval) :
      ∃ h ∈ H₁, ((z.coords 1 x : unitInterval) : ℝ) = h.evalReal (fun j ↦ (x j : ℝ)) := by
    obtain ⟨h, hh, hev⟩ := hH₁ (fun j ↦ (x j : ℝ)) fun j ↦ (x j).2; exact ⟨h, hh, (hτ₁ x).trans hev⟩
  let H : Finset (IntAffineForm m) := {IntAffineForm.zero, IntAffineForm.one} ∪ H₀ ∪ H₁ ∪
    H₀.image IntAffineForm.oneSub ∪ H₁.image IntAffineForm.oneSub
  let clampRealVec (y : Fin m → ℝ) : Fin m → unitInterval := fun j ↦ clampUnit (y j)
  have hclamp_cont : Continuous clampRealVec := continuous_pi fun j ↦
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp (continuous_apply j)
  let ζ : ZMap m (spiralDim i₀) := ⟨fun r ↦
    { toFun := fun x ↦ clampUnit (B x - (r.1 : ℝ))
      isMcNaughton' := by
        let τr (y : Fin m → ℝ) : ℝ := (clampUnit (B (clampRealVec y) - (r.1 : ℝ)) : ℝ)
        refine ⟨τr, ⟨H, ?_, fun y _ ↦ (clampUnit _).2, fun y hy ↦ ?_⟩, fun x ↦ ?_⟩
        · exact (continuous_subtype_val.comp ((continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp
            ((hB_cont.comp hclamp_cont).sub continuous_const))).continuousOn
        · let x : Fin m → unitInterval := fun j ↦ ⟨y j, hy j⟩
          have hcv : clampRealVec y = x := funext fun j ↦ Subtype.ext <|
            coe_clampUnit_mem (hy j).1 (hy j).2
          have hτ_eq : τr y = (clampUnit (B x - (r.1 : ℝ)) : ℝ) := by dsimp only [τr]; rw [hcv]
          rw [hτ_eq]; exact clampUnit_sub_mem_constituents h₀ h₁ r.1 x (hB_loop x)
        · have hcv : clampRealVec (fun j ↦ (x j : ℝ)) = x := funext fun j ↦ Subtype.ext <|
            coe_clampUnit_mem (x j).2.1 (x j).2.2
          dsimp only [τr]; rw [hcv] }⟩
  have hζ_mem (x : Fin m → unitInterval) : ζ x ∈ spiralSet i₀ := ⟨⟨B x, hB_mem x⟩, rfl⟩
  have hζ_proj (x : Fin m → unitInterval) : spiralProjZMap i₀ (ζ x) = z x := by
    change spiralProjZMap i₀ (spiralCurve i₀ (B x)) = z x
    rw [spiralProjZMap_spiralCurve i₀ (hB_mem x).1 (hB_mem x).2, hB_loop x]
  have hcok₁ : MVAlgebra.FreeMVAlgebra.polyFilter (spiralSet i₀) ≤
      MVAlgebra.Filter.coker (zMapLiftHom ζ) := by
    intro f hf; rw [MVAlgebra.Filter.mem_coker, MVAlgebra.FreeMVAlgebra.eq_iff_evalCube_eq]
    intro x; rw [evalCube_zMapLiftHom, MVAlgebra.FreeMVAlgebra.evalCube_mvOne]
    exact (MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff.mp hf) (hζ_mem x)
  let g₁ : MVHom (freeQuotient (spiralDim i₀) (spiralSet i₀)) (MVAlgebra.FreeMVAlgebra (Fin m)) :=
    (MVAlgebra.FreeMVAlgebra.polyFilter (spiralSet i₀)).quotientLift (zMapLiftHom ζ) hcok₁
  have hg₁_comp : g₁.comp (spiralProjHom i₀) = g₀ := by
    have hmk : (g₁.comp (spiralProjHom i₀)).comp
        (MVAlgebra.FreeMVAlgebra.polyFilter borderSet).quotientMkHom =
        g₀.comp (MVAlgebra.FreeMVAlgebra.polyFilter borderSet).quotientMkHom := by
      refine MVAlgebra.FreeMVAlgebra.ext_hom fun j ↦ ?_
      rw [MVHom.comp_apply, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply,
        MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply, hg₀_var j]
      change g₁ ((zMapQuotientHom (spiralProjZMap i₀) (spiralProjZMap_mapsTo i₀))
        ((MVAlgebra.FreeMVAlgebra.polyFilter borderSet).quotientMk
          (MVAlgebra.FreeMVAlgebra.var j))) = u j
      rw [zMapQuotientHom, MVAlgebra.Filter.quotientLift_quotientMk, MVHom.comp_apply,
        MVAlgebra.Filter.quotientMkHom_apply]
      change zMapLiftHom ζ (zMapLiftHom (spiralProjZMap i₀) (MVAlgebra.FreeMVAlgebra.var j)) = u j
      rw [MVAlgebra.FreeMVAlgebra.eq_iff_evalCube_eq]; intro x
      rw [evalCube_zMapLiftHom, evalCube_zMapLiftHom, MVAlgebra.FreeMVAlgebra.evalCube_var,
        hζ_proj x]
      exact MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply (u j) x
    ext q; induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
    exact DFunLike.congr_fun hmk f
  exact ⟨i₀, q₀.comp g₁, by rw [MVHom.comp_assoc, hg₁_comp, hqg]⟩

/-- Squared-spiral universal properties of `(spiralProjHom, spiralTransitionHom)`: triangle
compatibility `p_{i+1} ∘ h_{i+1} = h_i`, absence of backward factorizations `k ∘ h_j = h_i` for
`j < i`, and universal factoring of any homomorphism `Free(2)/ℬ → P` into a projective MV-algebra
`P`. -/
theorem lemmaRephrasesGlue :
    (∀ i : ℕ, (spiralTransitionHom i).comp (spiralProjHom (i + 1)) = spiralProjHom i) ∧
    (∀ i j : ℕ, j < i →
      ¬ ∃ k : MVHom (freeQuotient (spiralDim j) (spiralSet j))
        (freeQuotient (spiralDim i) (spiralSet i)),
        k.comp (spiralProjHom j) = spiralProjHom i) ∧
    (∀ {P : Type u} [MVAlgebra P], MVAlgebra.IsProjectiveMV P →
      ∀ g : MVHom (freeQuotient 2 borderSet) P,
        ∃ (i₀ : ℕ) (g' : MVHom (freeQuotient (spiralDim i₀) (spiralSet i₀)) P),
          g'.comp (spiralProjHom i₀) = g) :=
  ⟨spiralTransitionHom_comp_spiralProjHom, no_backward_hom_spiral,
    fun hP g ↦ exists_factor_of_isProjectiveMV hP g⟩

end FactorThroughSpiral

end Papers.arxiv_2303_06963
