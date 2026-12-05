module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_02339.ConverseLdp
public import Papers.arxiv_2309_02339.SailGeometry
public import Papers.arxiv_2309_02339.SailRefinement

import PaperLib.Geometry.Toric.LatticeConeChain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Theorem `pezzo12`, Reflexive Equality Characterization, and Examples

This module completes the proof of the main theorem (Theorem `pezzo12`) and verifies the concrete
examples from Section 3 of Bücking--Haase--Schaller--de Wiljes (`arXiv:2309.02339`):

1. **Finite lattice points `Δ ∩ ℤ²`** (`LdpPoly.latticePointsFinset`):
   - Explicit bounding-box finset with exact characterization
     `n ∈ P.latticePointsFinset ↔ toEuclid (intCastVec n) ∈ P.hullSet`.
2. **Theorem `pezzo12` & Theorem `theoCones`**:
   - `twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol`:
     `12 * ∑_{n ∈ Δ ∩ ℤ²} (κ_Δ(n) + 1)² = v(Δ) + v(Δ^*)`.
   - `six_mul_sum_kappa_sq_eq_area_add_dualArea`:
     `6 * ∑_{n ∈ Δ ∩ ℤ²} (κ_Δ(n) + 1)² = volume.real Δ + volume.real Δ^*`.
   - `twelve_le_nvol_add_dualNvol`: `12 ≤ v(Δ) + v(Δ^*)`.
   - `nvol_add_dualNvol_eq_twelve_iff_isReflexive`: `v(Δ) + v(Δ^*) = 12 ↔ P.IsReflexive`.
   - `theoCones`: intrinsic geometric cone-wise identity on `(P : LdpPoly) (i : Fin P.c)`
     expressing `12 * ∑_{n ∈ ∇_{σ_i}^∘ ∩ ℤ²} (κ_Δ(n) + 1)²` via genuine Lebesgue volumes of
     `∇_{σ_i} \ sail_{σ_i}` and the dual triangles `conv[m_{σ_i}, j]`.
   - `six_mul_sum_kappa_sq_of_latticePolytope`: intrinsic formulation directly on any planar
     lattice polytope `Δ : Set (EuclideanSpace ℝ (Fin 2))` (`AlgebraicGeometry.IsLatticePolytope Δ`)
     with `0 ∈ interior Δ` and primitive extreme points.
3. **Concrete examples from Section 3**:
   - `example1Poly` (`Δ = conv((0, -1), (3, 2), (-1, 2))`, Example `ex1`):
     dual vertices `(-1, 1), (0, -1/2), (3, 1)`, `v(Δ) = 12`, `v(Δ^*) = 6`,
     `12 ∑ (κ_Δ(n) + 1)² = 18`, non-reflexive.
   - `example1SailFamily`, `example1_dualChain_values`: Section 3 dual-chain example
     `K = 5`, `∑ det(τ^*) = 5 = 6 - 1`.

## Main declarations

- `Papers.arxiv_2309_02339.LdpPoly.latticePointsFinset`,
  `Papers.arxiv_2309_02339.LdpPoly.mem_latticePointsFinset_iff`.
- `Papers.arxiv_2309_02339.LdpPoly.twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol`
  (Theorem `pezzo12`),
  `Papers.arxiv_2309_02339.LdpPoly.six_mul_sum_kappa_sq_eq_area_add_dualArea`
  (Introduction formula),
  `Papers.arxiv_2309_02339.LdpPoly.twelve_le_nvol_add_dualNvol`,
  `Papers.arxiv_2309_02339.LdpPoly.nvol_add_dualNvol_eq_twelve_iff_isReflexive`,
  `Papers.arxiv_2309_02339.LdpPoly.theoCones`,
  `Papers.arxiv_2309_02339.six_mul_sum_kappa_sq_of_latticePolytope`.
- `Papers.arxiv_2309_02339.example1Poly`, `Papers.arxiv_2309_02339.example1_values`,
  `Papers.arxiv_2309_02339.example1SailFamily`,
  `Papers.arxiv_2309_02339.example1_dualChain_values`.

## Source correspondence

- `main.tex`:
  - Section 1 (unnumbered equation ):
    `six_mul_sum_kappa_sq_eq_area_add_dualArea`, `six_mul_sum_kappa_sq_of_latticePolytope`.
  - Section 3: `twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol`,
    `twelve_le_nvol_add_dualNvol`, `nvol_add_dualNvol_eq_twelve_iff_isReflexive`.
  - Section 3 ( and Section 3 dual-chain example):
    `example1Poly`, `example1_values`, `example1_dualChain_values`.
-/

@[expose] public section

open Finset TauCeti.Toric PaperLib.Toric
open scoped BigOperators EuclideanGeometry

namespace Papers.arxiv_2309_02339

namespace LdpPoly

/-! ### 1. Finite lattice points `Δ ∩ ℤ²` and cone-interior partition -/

/-- Explicit integer bounding box containing all lattice points of `Δ = P.hullSet`. -/
def latticeBound (P : LdpPoly) : ℕ :=
  (Finset.univ.sup fun i : Fin P.c ↦ max (P.verts i 0).natAbs (P.verts i 1).natAbs) + 1

/-- Every lattice point `n ∈ Δ ∩ ℤ²` has both coordinates bounded by `P.latticeBound`. -/
theorem coord_le_latticeBound_of_mem_hullSet (P : LdpPoly) {n : Fin 2 → ℤ}
    (hn : toEuclid (intCastVec n) ∈ P.hullSet) (k : Fin 2) :
    |(n k : ℝ)| ≤ (P.latticeBound : ℝ) := by
  have hsub : P.hullSet ⊆ {z : EuclideanSpace ℝ (Fin 2) | |z k| ≤ (P.latticeBound : ℝ)} := by
    rw [hullSet_def, Polygon.hull_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      rw [Set.mem_ofPred_eq, polygon_apply, toEuclid_apply, intCastVec_apply]
      have h1 : (P.verts i k).natAbs ≤ P.latticeBound := by
        have hle : (P.verts i k).natAbs ≤ max (P.verts i 0).natAbs (P.verts i 1).natAbs := by
          fin_cases k
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hsup : max (P.verts i 0).natAbs (P.verts i 1).natAbs ≤
            Finset.univ.sup (fun j : Fin P.c ↦ max (P.verts j 0).natAbs (P.verts j 1).natAbs) :=
          Finset.le_sup (f := fun j : Fin P.c ↦ max (P.verts j 0).natAbs (P.verts j 1).natAbs)
            (Finset.mem_univ i)
        dsimp only [latticeBound]; omega
      have habs : |(P.verts i k : ℝ)| = ((P.verts i k).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
      rw [habs]
      exact_mod_cast h1
    · intro a ha b hb s t hs ht hst
      rw [Set.mem_ofPred_eq] at ha hb ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |s * a k + t * b k| ≤ |s * a k| + |t * b k| := abs_add_le _ _
        _ = s * |a k| + t * |b k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s * (P.latticeBound : ℝ) + t * (P.latticeBound : ℝ) := by nlinarith
        _ = (P.latticeBound : ℝ) := by linear_combination (P.latticeBound : ℝ) * hst
  simpa using hsub hn

/-- The finite set `Δ ∩ ℤ²` of all lattice points in `P.hullSet`. -/
noncomputable def latticePointsFinset (P : LdpPoly) : Finset (Fin 2 → ℤ) := by
  classical
  let B : ℤ := P.latticeBound
  exact ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image fun p : ℤ × ℤ ↦ ![p.1, p.2]).filter
    fun n ↦ toEuclid (intCastVec n) ∈ P.hullSet

/-- Exact membership characterization for `P.latticePointsFinset`:
`n ∈ P.latticePointsFinset ↔ toEuclid (intCastVec n) ∈ P.hullSet`. -/
@[simp, grind =] theorem mem_latticePointsFinset_iff (P : LdpPoly) (n : Fin 2 → ℤ) :
    n ∈ P.latticePointsFinset ↔ toEuclid (intCastVec n) ∈ P.hullSet := by
  classical
  simp only [latticePointsFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, and_iff_right_iff_imp]
  intro hn
  refine ⟨(n 0, n 1), ⟨?_, ?_⟩, ?_⟩
  · have h := P.coord_le_latticeBound_of_mem_hullSet hn 0
    rw [abs_le] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have h := P.coord_le_latticeBound_of_mem_hullSet hn 1
    rw [abs_le] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · ext k; fin_cases k <;> rfl

/-- If `v ∈ ℤ²` is primitive and `V • n = d • v` with `0 < d`, then `V ∣ d` (hence `V ≤ d`). -/
private lemma dvd_of_smul_eq_primitive {v n : Fin 2 → ℤ} {V d : ℤ}
    (hv : TauCeti.IsPrimitive v) (heq : V • n = d • v) : V ∣ d := by
  have hdvd : ∀ k : Fin 2, V ∣ d * v k := by
    intro k
    refine ⟨n k, ?_⟩
    have hk := congrFun heq k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hg : Nat.gcd (v 0).natAbs (v 1).natAbs = 1 := by
    have hprim := isPrimitiveLatticeVector_iff_isPrimitive.mpr hv
    apply hprim.2
    intro k; fin_cases k
    · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hbez := Nat.gcd_eq_gcd_ab (v 0).natAbs (v 1).natAbs
  rw [hg] at hbez
  set s0 : ℤ := if 0 ≤ v 0 then 1 else -1
  set s1 : ℤ := if 0 ≤ v 1 then 1 else -1
  have ha0 : ((v 0).natAbs : ℤ) = s0 * v 0 := by dsimp only [s0]; split_ifs with h <;> omega
  have ha1 : ((v 1).natAbs : ℤ) = s1 * v 1 := by dsimp only [s1]; split_ifs with h <;> omega
  rw [ha0, ha1] at hbez
  have hcomb := dvd_add
    (dvd_mul_of_dvd_right (hdvd 0) (s0 * Nat.gcdA (v 0).natAbs (v 1).natAbs))
    (dvd_mul_of_dvd_right (hdvd 1) (s1 * Nat.gcdB (v 0).natAbs (v 1).natAbs))
  have hlin : s0 * Nat.gcdA (v 0).natAbs (v 1).natAbs * (d * v 0) +
      s1 * Nat.gcdB (v 0).natAbs (v 1).natAbs * (d * v 1) = d := by
    linear_combination -d * hbez
  rwa [hlin] at hcomb

private lemma mem_coneTriangleInterior_of_mem_hullSet_and_cone (P : LdpPoly)
    {i : Fin P.c} {n : Fin 2 → ℤ}
    (hn_hull : toEuclid (intCastVec n) ∈ P.hullSet)
    (hn_cone : intCastVec n ∈ planarCyclicMaxCone P.verts i)
    (hn_ne0 : n ≠ 0)
    (hkap_lt : P.kappa (toEuclid (intCastVec n)) + 1 ≠ 0) :
    IsInConeTriangleInterior (P.verts i) (P.verts (cyclicNext i)) n := by
  have hdetR : 0 < finTwoDet (intCastVec (P.verts i)) (intCastVec (P.verts (cyclicNext i))) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i
  have ⟨h1R, h2R⟩ := (mem_planarTwoRayCone_iff_det hdetR).1 hn_cone
  rw [finTwoDet_intCastVec] at h1R h2R
  have h1 : 0 ≤ finTwoDet (P.verts i) n := by exact_mod_cast h1R
  have h2 : 0 ≤ finTwoDet n (P.verts (cyclicNext i)) := by exact_mod_cast h2R
  have hkap_eq := P.kappa_eq_coneKappa hn_cone
  have hkap_ge : -1 ≤ P.kappa (toEuclid (intCastVec n)) :=
    (P.mem_hullSet_iff_neg_one_le_kappa _).1 hn_hull
  have hkap_gt : -1 < P.kappa (toEuclid (intCastVec n)) :=
    lt_of_le_of_ne hkap_ge fun h ↦ hkap_lt (by linarith)
  rw [hkap_eq, coneKappa_def] at hkap_gt
  have hVpos : (0 : ℚ) < ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) :=
    Int.cast_pos.mpr (P.det_pos i)
  have hsum_lt : finTwoDet n (P.verts (cyclicNext i)) + finTwoDet (P.verts i) n <
      finTwoDet (P.verts i) (P.verts (cyclicNext i)) := by
    have hq : -((finTwoDet n (P.verts (cyclicNext i)) + finTwoDet (P.verts i) n : ℤ) : ℚ) /
        ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) > -1 := by
      exact_mod_cast hkap_gt
    have hq' : ((finTwoDet n (P.verts (cyclicNext i)) + finTwoDet (P.verts i) n : ℤ) : ℚ) <
        ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) := by
      rw [gt_iff_lt, lt_div_iff₀ hVpos] at hq; linarith
    exact_mod_cast hq'
  have h1_pos : 0 < finTwoDet (P.verts i) n := by
    rcases lt_or_eq_of_le h1 with hpos | h0
    · exact hpos
    · exfalso
      have hcr := finTwoDet_smul_eq (P.verts i) (P.verts (cyclicNext i)) n
      rw [← h0, zero_smul, add_zero] at hcr
      have hpos_det2 : 0 < finTwoDet n (P.verts (cyclicNext i)) := by
        rcases lt_or_eq_of_le h2 with hp | h02
        · exact hp
        · exfalso
          rw [← h02, zero_smul] at hcr
          apply hn_ne0; ext k
          have hk := congrFun hcr k
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
          exact (mul_eq_zero.mp hk).resolve_left (P.det_pos i).ne'
      have hle := Int.le_of_dvd hpos_det2 (dvd_of_smul_eq_primitive (P.prim i) hcr)
      omega
  have h2_pos : 0 < finTwoDet n (P.verts (cyclicNext i)) := by
    rcases lt_or_eq_of_le h2 with hpos | h0
    · exact hpos
    · exfalso
      have hcr := finTwoDet_smul_eq (P.verts i) (P.verts (cyclicNext i)) n
      rw [← h0, zero_smul, zero_add] at hcr
      have hle := Int.le_of_dvd h1_pos (dvd_of_smul_eq_primitive (P.prim (cyclicNext i)) hcr)
      omega
  rw [isInConeTriangleInterior_iff]
  exact ⟨h2_pos, h1_pos, hsum_lt⟩

/-! ### 2. Main Theorem (`pezzo12`), lower bound, and reflexive equality -/

/-- **Theorem `pezzo12` (Main Combinatorial Identity, Section 3)**:
for every LDP polygon `Δ` (`P : LdpPoly`),
`12 * ∑_{n ∈ Δ ∩ ℤ²} (κ_Δ(n) + 1)² = v(Δ) + v(Δ^*)`. -/
theorem twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol (P : LdpPoly) :
    12 * ∑ n ∈ P.latticePointsFinset, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 =
      ((P.nvol + P.dualNvol : ℚ) : ℝ) := by
  classical
  obtain ⟨S⟩ := P.exists_sailFamily
  let V : Fin P.c → ℕ := fun i ↦ (finTwoDet (P.verts i) (P.verts (cyclicNext i))).toNat
  have hV : ∀ i : Fin P.c, finTwoDet (P.verts i) (P.verts (cyclicNext i)) = (V i : ℤ) := fun i ↦
    (Int.toNat_of_nonneg (P.det_pos i).le).symm
  have hVpos : ∀ i : Fin P.c, 0 < V i := fun i ↦ by have := P.det_pos i; have := hV i; omega
  let a : Fin P.c → ℕ := fun i ↦ coneGenParam (P.prim i) (P.det_pos i)
  have ha_lt : ∀ i : Fin P.c, a i < V i := fun i ↦ by
    have := coneGenParam_lt (P.prim i) (P.det_pos i); rw [hV i] at this; exact_mod_cast this
  let w : Fin P.c → (Fin 2 → ℤ) := fun i ↦ (exists_coneGenVec (P.prim i) (P.det_pos i)).choose
  have hw : ∀ i : Fin P.c, (V i : ℤ) • w i = (a i : ℤ) • P.verts i + P.verts (cyclicNext i) :=
    fun i ↦ by
      have h : finTwoDet (P.verts i) (P.verts (cyclicNext i)) • w i =
          (a i : ℤ) • P.verts i + P.verts (cyclicNext i) :=
        (exists_coneGenVec (P.prim i) (P.det_pos i)).choose_spec
      rwa [← hV i]
  have hcop : ∀ i : Fin P.c, Nat.Coprime (a i) (V i) := fun i ↦ by
    have hc := coneGenParam_coprime (P.prim i) (P.prim (cyclicNext i)) (P.det_pos i)
    have hnat : (finTwoDet (P.verts i) (P.verts (cyclicNext i))).natAbs = V i := by
      rw [hV i]; exact Int.natAbs_natCast (V i)
    rwa [hnat] at hc
  let T : Fin P.c → Finset (Fin 2 → ℤ) := fun i ↦
    coneTriangleInteriorFinset (P.verts i) (P.verts (cyclicNext i)) (w i) (a i) (V i)
  have hmemT : ∀ i : Fin P.c, ∀ n : Fin 2 → ℤ,
      n ∈ T i ↔ IsInConeTriangleInterior (P.verts i) (P.verts (cyclicNext i)) n := fun i n ↦
    mem_coneTriangleInteriorFinset_iff (P.prim i) (hV i) (hVpos i) (hcop i) (hw i) n
  have hT_sub : ∀ i : Fin P.c, T i ⊆ P.latticePointsFinset := by
    intro i n hn
    rw [hmemT i n, isInConeTriangleInterior_iff] at hn
    have hcone : intCastVec n ∈ planarCyclicMaxCone P.verts i := by
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
        (by rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i),
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact ⟨by exact_mod_cast hn.2.1.le, by exact_mod_cast hn.1.le⟩
    rw [mem_latticePointsFinset_iff, P.mem_hullSet_iff_neg_one_le_kappa,
      P.kappa_eq_coneKappa hcone, coneKappa_def]
    have hVQ : (0 : ℚ) < ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) :=
      Int.cast_pos.mpr (P.det_pos i)
    have hq : (-1 : ℚ) ≤ -((finTwoDet n (P.verts (cyclicNext i)) +
        finTwoDet (P.verts i) n : ℤ) : ℚ) /
        ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) := by
      rw [le_div_iff₀ hVQ]
      have hle : ((finTwoDet n (P.verts (cyclicNext i)) + finTwoDet (P.verts i) n : ℤ) : ℚ) ≤
          ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) :=
        Int.cast_le.mpr hn.2.2.le
      linarith
    exact_mod_cast hq
  have h0_notMem_T : ∀ i : Fin P.c, (0 : Fin 2 → ℤ) ∉ T i := by
    intro i h0
    rw [hmemT i, isInConeTriangleInterior_iff, finTwoDet_zero_left] at h0
    omega
  have hT_disj : Pairwise fun i j : Fin P.c ↦ Disjoint (T i) (T j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro n hni hnj
    rw [hmemT i n, isInConeTriangleInterior_iff] at hni
    rw [hmemT j n, isInConeTriangleInterior_iff] at hnj
    have hci : intCastVec n ∈ planarCyclicMaxCone P.verts i := by
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
        (by rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i),
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact ⟨by exact_mod_cast hni.2.1.le, by exact_mod_cast hni.1.le⟩
    have hcj : intCastVec n ∈ planarCyclicMaxCone P.verts j := by
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
        (by rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos j),
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact ⟨by exact_mod_cast hnj.2.1.le, by exact_mod_cast hnj.1.le⟩
    by_cases hjn : j = cyclicNext i
    · subst hjn
      have hdet1 : 0 < finTwoDet (intCastVec (P.verts i))
          (intCastVec (P.verts (cyclicNext i))) := by
        rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i
      have hdet2 : 0 < finTwoDet (intCastVec (P.verts (cyclicNext i)))
          (intCastVec (P.verts (cyclicNext (cyclicNext i)))) := by
        rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos (cyclicNext i)
      have hray := planarTwoRayCone_inf_eq_ray hdet1 hdet2
      have hmem : intCastVec n ∈ PointedCone.hull ℝ {intCastVec (P.verts (cyclicNext i))} :=
        hray ▸ ⟨hci, hcj⟩
      obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.1 hmem
      have hdet0 : finTwoDet (intCastVec n) (intCastVec (P.verts (cyclicNext i))) = 0 := by
        rw [← ht, finTwoDet_smul_left, finTwoDet_self, mul_zero]
      rw [finTwoDet_intCastVec] at hdet0
      have h0 : finTwoDet n (P.verts (cyclicNext i)) = 0 := by exact_mod_cast hdet0
      omega
    · by_cases hin : i = cyclicNext j
      · subst hin
        have hdet1 : 0 < finTwoDet (intCastVec (P.verts j))
            (intCastVec (P.verts (cyclicNext j))) := by
          rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos j
        have hdet2 : 0 < finTwoDet (intCastVec (P.verts (cyclicNext j)))
            (intCastVec (P.verts (cyclicNext (cyclicNext j)))) := by
          rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos (cyclicNext j)
        have hray := planarTwoRayCone_inf_eq_ray hdet1 hdet2
        have hmem : intCastVec n ∈ PointedCone.hull ℝ {intCastVec (P.verts (cyclicNext j))} :=
          hray ▸ ⟨hcj, hci⟩
        obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.1 hmem
        have hdet0 : finTwoDet (intCastVec (P.verts (cyclicNext j))) (intCastVec n) = 0 := by
          rw [← ht, finTwoDet_smul_right, finTwoDet_self, mul_zero]
        rw [finTwoDet_intCastVec] at hdet0
        have h0 : finTwoDet (P.verts (cyclicNext j)) n = 0 := by exact_mod_cast hdet0
        omega
      · have hbot := P.nonadjacent_inf_eq_bot (Ne.symm hij) hjn hin
        have hmem_bot : intCastVec n ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) := hbot ▸ ⟨hci, hcj⟩
        rw [Submodule.mem_bot, intCastVec_eq_zero_iff] at hmem_bot
        rw [hmem_bot, finTwoDet_zero_left] at hni; omega
  have hsum_split : ∑ n ∈ P.latticePointsFinset, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 =
      1 + ∑ i : Fin P.c,
        ((∑ n ∈ T i, (coneKappa (P.verts i) (P.verts (cyclicNext i)) n + 1) ^ 2 : ℚ) : ℝ) := by
    let U : Finset (Fin 2 → ℤ) := insert 0 (Finset.univ.biUnion T)
    have hU_sub : U ⊆ P.latticePointsFinset := by
      intro n hn
      rcases Finset.mem_insert.1 hn with rfl | hbi
      · rw [mem_latticePointsFinset_iff, map_zero, toEuclid_zero]; exact P.zero_mem_hullSet
      · obtain ⟨i, _, hni⟩ := Finset.mem_biUnion.1 hbi
        exact hT_sub i hni
    have hsum_eq_U : ∑ n ∈ P.latticePointsFinset, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 =
        ∑ n ∈ U, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 := by
      refine (Finset.sum_subset hU_sub fun n hnP hnU ↦ ?_).symm
      by_contra hne
      have hkap_ne : P.kappa (toEuclid (intCastVec n)) + 1 ≠ 0 :=
        fun h0 ↦ hne (by rw [h0]; ring)
      have hn_ne0 : n ≠ 0 := fun h0 ↦ hnU (h0 ▸ Finset.mem_insert_self _ _)
      obtain ⟨i, hni⟩ := P.exists_mem_planarCyclicMaxCone (intCastVec n)
      have hint := P.mem_coneTriangleInterior_of_mem_hullSet_and_cone
        ((mem_latticePointsFinset_iff P n).1 hnP) hni hn_ne0 hkap_ne
      exact hnU (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ i, (hmemT i n).2 hint⟩))
    rw [hsum_eq_U]
    have h0_notMem_bi : (0 : Fin 2 → ℤ) ∉ Finset.univ.biUnion T := by
      rw [Finset.mem_biUnion]; push Not; intro i _; exact h0_notMem_T i
    rw [Finset.sum_insert h0_notMem_bi, map_zero, toEuclid_zero, P.kappa_zero, zero_add, one_pow]
    congr 1
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hT_disj hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hmemT i n, isInConeTriangleInterior_iff] at hn
    have hcone : intCastVec n ∈ planarCyclicMaxCone P.verts i := by
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
        (by rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i),
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact ⟨by exact_mod_cast hn.2.1.le, by exact_mod_cast hn.1.le⟩
    rw [P.kappa_eq_coneKappa hcone]
  rw [hsum_split, mul_add, mul_one, Finset.mul_sum]
  have hcone_id : ∀ i : Fin P.c,
      12 * ((∑ n ∈ T i, (coneKappa (P.verts i) (P.verts (cyclicNext i)) n + 1) ^ 2 : ℚ) : ℝ) =
      (((S i).complementNvol + (S i).dualTrianglesNvol : ℚ) : ℝ) := by
    intro i
    have hq := ConeSail.cone_identity (P.prim i) (P.prim (cyclicNext i)) (S i)
      (hV i) (ha_lt i) (hw i)
    exact_mod_cast hq
  simp_rw [hcone_id]
  have hsumQ : (12 : ℚ) + ∑ i : Fin P.c, ((S i).complementNvol + (S i).dualTrianglesNvol) =
      P.nvol + P.dualNvol := by
    have hdiff := P.twelve_eq_dualNvol_add_sails_sub S
    rw [Finset.sum_add_distrib]
    have hcomp_sum : ∑ i : Fin P.c, (S i).complementNvol =
        P.nvol - (P.refinedRayCount S : ℚ) := by
      simp_rw [ConeSail.complementNvol_def, Finset.sum_sub_distrib, ← P.nvol_def,
        P.refinedRayCount_def]
      push_cast; rfl
    rw [hcomp_sum]
    linarith
  exact_mod_cast hsumQ

/-- **Introduction area formula**:
`6 * ∑_{n ∈ Δ ∩ ℤ²} (κ_Δ(n) + 1)² = area(Δ) + area(Δ^*)` where
`area = MeasureTheory.volume.real`. -/
theorem six_mul_sum_kappa_sq_eq_area_add_dualArea (P : LdpPoly) :
    6 * ∑ n ∈ P.latticePointsFinset, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 =
      MeasureTheory.volume.real P.hullSet + MeasureTheory.volume.real P.dualSet := by
  have h12 := P.twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol
  rw [Rat.cast_add, P.nvol_eq_two_mul_volume_real, P.dualNvol_eq_two_mul_volume_real] at h12
  linarith

/-- **Lower bound in Theorem `pezzo12`**: every LDP polygon satisfies `v(Δ) + v(Δ^*) ≥ 12`. -/
theorem twelve_le_nvol_add_dualNvol (P : LdpPoly) : (12 : ℚ) ≤ P.nvol + P.dualNvol := by
  have h12 := P.twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol
  have h0_mem : (0 : Fin 2 → ℤ) ∈ P.latticePointsFinset := by
    rw [mem_latticePointsFinset_iff, map_zero, toEuclid_zero]; exact P.zero_mem_hullSet
  have hge : (1 : ℝ) ≤
      ∑ n ∈ P.latticePointsFinset, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 := by
    have h1 := Finset.single_le_sum (f := fun n ↦ (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2)
      (fun _ _ ↦ sq_nonneg _) h0_mem
    simpa [map_zero, toEuclid_zero, P.kappa_zero] using h1
  have h12R : (12 : ℝ) ≤ ((P.nvol + P.dualNvol : ℚ) : ℝ) := by linarith
  exact_mod_cast h12R

/-- **Reflexive equality characterization in Theorem `pezzo12`**:
`v(Δ) + v(Δ^*) = 12 ↔ P.IsReflexive`. -/
theorem nvol_add_dualNvol_eq_twelve_iff_isReflexive (P : LdpPoly) :
    P.nvol + P.dualNvol = 12 ↔ P.IsReflexive := by
  have h0_mem : (0 : Fin 2 → ℤ) ∈ P.latticePointsFinset := by
    rw [mem_latticePointsFinset_iff, map_zero, toEuclid_zero]; exact P.zero_mem_hullSet
  have heq_iff_boundary : P.nvol + P.dualNvol = 12 ↔
      ∀ n ∈ P.latticePointsFinset, n ≠ 0 → P.kappa (toEuclid (intCastVec n)) = -1 := by
    have h12 := P.twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol
    have hsplit : ∑ n ∈ P.latticePointsFinset, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 =
        1 + ∑ n ∈ P.latticePointsFinset.erase 0, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ h0_mem, map_zero, toEuclid_zero, P.kappa_zero, zero_add,
        one_pow]
    constructor
    · intro h12eq n hn hne
      have hsum0 : ∑ m ∈ P.latticePointsFinset.erase 0,
          (P.kappa (toEuclid (intCastVec m)) + 1) ^ 2 = 0 := by
        rw [h12eq, hsplit] at h12
        push_cast at h12
        linarith
      have hn_erase : n ∈ P.latticePointsFinset.erase 0 := Finset.mem_erase.2 ⟨hne, hn⟩
      have hsq0 : (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum0 n hn_erase
      have hadd0 : P.kappa (toEuclid (intCastVec n)) + 1 = 0 := sq_eq_zero_iff.1 hsq0
      linarith
    · intro hall
      have hsum0 : ∑ m ∈ P.latticePointsFinset.erase 0,
          (P.kappa (toEuclid (intCastVec m)) + 1) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_erase] at hm
        rw [hall m hm.2 hm.1]; ring
      rw [hsplit, hsum0, add_zero, mul_one] at h12
      exact_mod_cast h12.symm
  rw [heq_iff_boundary, isReflexive_iff]
  constructor
  · intro hall i
    have hVpos := P.det_pos i
    by_cases hV1 : finTwoDet (P.verts i) (P.verts (cyclicNext i)) = 1
    · refine ⟨smoothPairDual (P.verts i) (P.verts (cyclicNext i)), ?_⟩
      rw [dualVert_def, coneDual_eq_smoothPairDual hV1]
    · set V := finTwoDet (P.verts i) (P.verts (cyclicNext i))
      have hVgt1 : 1 < V := by omega
      set a := coneGenParam (P.prim i) hVpos
      have ha_lt_nat : a < V.natAbs := coneGenParam_lt (P.prim i) hVpos
      have ha_lt : (a : ℤ) < V := by omega
      have hcop : Nat.Coprime a V.natAbs :=
        coneGenParam_coprime (P.prim i) (P.prim (cyclicNext i)) hVpos
      have ha_pos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, Nat.coprime_zero_left] at hcop
        omega
      obtain ⟨w, hw⟩ := exists_coneGenVec (P.prim i) hVpos
      have hd1 : finTwoDet (P.verts i) w = 1 := by
        have h := congrArg (finTwoDet (P.verts i)) hw
        rw [finTwoDet_smul_right, finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_self,
          mul_zero, zero_add] at h
        exact mul_left_cancel₀ hVpos.ne' (by linarith)
      have hd2 : finTwoDet w (P.verts (cyclicNext i)) = (a : ℤ) := by
        have h := congrArg (fun z ↦ finTwoDet z (P.verts (cyclicNext i))) hw
        rw [finTwoDet_smul_left, finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_self,
          add_zero] at h
        exact mul_left_cancel₀ hVpos.ne' (by linarith)
      have hw_cone : intCastVec w ∈ planarCyclicMaxCone P.verts i := by
        rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
          (by rw [finTwoDet_intCastVec]; exact_mod_cast hVpos),
          finTwoDet_intCastVec, finTwoDet_intCastVec, hd1, hd2]
        exact ⟨by norm_num, by exact_mod_cast (by omega : (0 : ℤ) ≤ a)⟩
      have hw_kap : P.kappa (toEuclid (intCastVec w)) = -(((a : ℤ) + 1 : ℤ) : ℝ) / (V : ℝ) := by
        rw [P.kappa_eq_coneKappa hw_cone, coneKappa_def, hd1, hd2]
        push_cast; rfl
      have hw_mem : w ∈ P.latticePointsFinset := by
        rw [mem_latticePointsFinset_iff, P.mem_hullSet_iff_neg_one_le_kappa, hw_kap]
        have hVR : (0 : ℝ) < (V : ℝ) := Int.cast_pos.mpr hVpos
        rw [le_div_iff₀ hVR]
        have hle : (((a : ℤ) + 1 : ℤ) : ℝ) ≤ (V : ℝ) :=
          Int.cast_le.mpr (by omega : (a : ℤ) + 1 ≤ V)
        linarith
      have hw_ne0 : w ≠ 0 := fun h0 ↦ by rw [h0, finTwoDet_zero_right] at hd1; omega
      have hkap_eq : P.kappa (toEuclid (intCastVec w)) = -1 := hall w hw_mem hw_ne0
      rw [hw_kap] at hkap_eq
      have hVR : (V : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hVpos.ne'
      have ha_eq : (a : ℤ) + 1 = V := by
        rw [div_eq_iff hVR] at hkap_eq
        have : (((a : ℤ) + 1 : ℤ) : ℝ) = (V : ℝ) := by linarith
        exact_mod_cast this
      have hdiff : V • (w - P.verts i) = P.verts (cyclicNext i) - P.verts i := by
        ext k
        have hk := congrFun hw k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        linear_combination hk + P.verts i k * ha_eq
      refine ⟨![-(w 1 - P.verts i 1), w 0 - P.verts i 0], ?_⟩
      rw [dualVert_def, coneDual_def]
      have hVQ : (V : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hVpos.ne'
      ext k
      have h0 := congrFun hdiff 0
      have h1 := congrFun hdiff 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
      have h0Q : (V : ℚ) * ((w 0 : ℚ) - (P.verts i 0 : ℚ)) =
          (P.verts (cyclicNext i) 0 : ℚ) - (P.verts i 0 : ℚ) := by exact_mod_cast h0
      have h1Q : (V : ℚ) * ((w 1 : ℚ) - (P.verts i 1 : ℚ)) =
          (P.verts (cyclicNext i) 1 : ℚ) - (P.verts i 1 : ℚ) := by exact_mod_cast h1
      fin_cases k
      · simp only [Pi.smul_apply, intToRatVec_apply, smul_eq_mul]
        change (V : ℚ)⁻¹ * ((smoothPairDual (P.verts i) (P.verts (cyclicNext i)) 0 : ℤ) : ℚ) =
          ((-(w 1 - P.verts i 1) : ℤ) : ℚ)
        rw [smoothPairDual_zero]; push_cast
        apply mul_left_cancel₀ hVQ
        have hmul : (V : ℚ) * ((V : ℚ)⁻¹ * ((P.verts i 1 : ℚ) - (P.verts (cyclicNext i) 1 : ℚ))) =
            (P.verts i 1 : ℚ) - (P.verts (cyclicNext i) 1 : ℚ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hVQ, one_mul]
        linear_combination hmul + h1Q
      · simp only [Pi.smul_apply, intToRatVec_apply, smul_eq_mul]
        change (V : ℚ)⁻¹ * ((smoothPairDual (P.verts i) (P.verts (cyclicNext i)) 1 : ℤ) : ℚ) =
          ((w 0 - P.verts i 0 : ℤ) : ℚ)
        rw [smoothPairDual_one]; push_cast
        apply mul_left_cancel₀ hVQ
        have hmul : (V : ℚ) * ((V : ℚ)⁻¹ * ((P.verts (cyclicNext i) 0 : ℚ) - (P.verts i 0 : ℚ))) =
            (P.verts (cyclicNext i) 0 : ℚ) - (P.verts i 0 : ℚ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hVQ, one_mul]
        linear_combination hmul - h0Q
  · intro hrefl n hn hne
    obtain ⟨i, hni⟩ := P.exists_mem_planarCyclicMaxCone (intCastVec n)
    obtain ⟨m, hm⟩ := hrefl i
    have hkap_eq : P.kappa (toEuclid (intCastVec n)) = ((m 0 * n 0 + m 1 * n 1 : ℤ) : ℝ) := by
      have hni' : WithLp.ofLp (toEuclid (intCastVec n)) ∈ planarCyclicMaxCone P.verts i := hni
      rw [P.kappa_eq_euclidDot_dualVert hni', dualPolygon_apply, euclidDot_ratToReal_intCast,
        hm, ratDot_apply]
      simp only [intToRatVec_apply]; push_cast; rfl
    have hge : -1 ≤ P.kappa (toEuclid (intCastVec n)) :=
      (P.mem_hullSet_iff_neg_one_le_kappa _).1 ((mem_latticePointsFinset_iff P n).1 hn)
    have hlt : P.kappa (toEuclid (intCastVec n)) < 0 := by
      rw [P.kappa_eq_coneKappa hni, coneKappa_def]
      have hdetR : 0 < finTwoDet (intCastVec (P.verts i))
          (intCastVec (P.verts (cyclicNext i))) := by
        rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i
      have ⟨h1R, h2R⟩ := (mem_planarTwoRayCone_iff_det hdetR).1 hni
      rw [finTwoDet_intCastVec] at h1R h2R
      have h1 : 0 ≤ finTwoDet (P.verts i) n := by exact_mod_cast h1R
      have h2 : 0 ≤ finTwoDet n (P.verts (cyclicNext i)) := by exact_mod_cast h2R
      have hsum_pos : 0 < finTwoDet n (P.verts (cyclicNext i)) + finTwoDet (P.verts i) n := by
        by_contra h0
        have heq1 : finTwoDet (P.verts i) n = 0 := by omega
        have heq2 : finTwoDet n (P.verts (cyclicNext i)) = 0 := by omega
        have hcr := finTwoDet_smul_eq (P.verts i) (P.verts (cyclicNext i)) n
        rw [heq1, heq2, zero_smul, zero_smul, add_zero] at hcr
        apply hne; ext k
        have hk := congrFun hcr k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left (P.det_pos i).ne'
      have hq : -((finTwoDet n (P.verts (cyclicNext i)) + finTwoDet (P.verts i) n : ℤ) : ℚ) /
          ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (Int.cast_pos.mpr hsum_pos))
          (Int.cast_pos.mpr (P.det_pos i))
      exact_mod_cast hq
    rw [hkap_eq] at hge hlt ⊢
    have hZ1 : (-1 : ℤ) ≤ m 0 * n 0 + m 1 * n 1 := by exact_mod_cast hge
    have hZ2 : m 0 * n 0 + m 1 * n 1 < 0 := by exact_mod_cast hlt
    have hZeq : m 0 * n 0 + m 1 * n 1 = -1 := by omega
    exact_mod_cast hZeq

/-- **Theorem `theoCones` (Equation `eq:sail`) on genuine Euclidean geometry**:
for every LDP polygon `P : LdpPoly` and every spanning cone `σ_i = cone(r_i, r_{i+1})`,
`12 ∑_{n ∈ ∇_{σ_i}^∘ ∩ ℤ²} (κ_Δ(n) + 1)²` equals
`2 · area(∇_{σ_i} \ sail_{σ_i}) + ∑_j 2 · area(conv[m_{σ_i}, j])`. -/
theorem theoCones (P : LdpPoly) (i : Fin P.c) :
    12 * ∑ n ∈ @Finset.filter _
        (fun n ↦ toEuclid (intCastVec n) ∈
          interior (coneTriangleSet (P.verts i) (P.verts (cyclicNext i))))
        (Classical.decPred _) P.latticePointsFinset,
      (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 =
      2 * MeasureTheory.volume.real
          (coneComplementSet (P.verts i) (P.verts (cyclicNext i))) +
        ∑ j ∈ Finset.range ((P.coneSail i).k - 1),
          if hj : j + 1 < (P.coneSail i).k then
            2 * MeasureTheory.volume.real
              (ratTriangleSet (coneDual (P.verts i) (P.verts (cyclicNext i)))
                (intToRatVec ((P.coneSail i).dualVec ⟨j, by omega⟩))
                (intToRatVec ((P.coneSail i).dualVec ⟨j + 1, hj⟩)))
          else 0 := by
  classical
  let u₁ := P.verts i
  let u₂ := P.verts (cyclicNext i)
  let S := P.coneSail i
  set V : ℕ := (finTwoDet u₁ u₂).natAbs
  have hV_eq : finTwoDet u₁ u₂ = (V : ℤ) := (Int.natAbs_of_nonneg (P.det_pos i).le).symm
  have hfilter : (P.latticePointsFinset.filter fun n ↦
      toEuclid (intCastVec n) ∈ interior (coneTriangleSet u₁ u₂)) =
      coneTriangleInteriorPts u₁ u₂ := by
    ext n
    rw [Finset.mem_filter, mem_latticePointsFinset_iff,
      mem_interior_coneTriangleSet_iff (P.det_pos i), mem_coneTriangleInteriorPts_iff (P.det_pos i),
      and_iff_right_iff_imp]
    intro hint
    rw [isInConeTriangleInterior_iff] at hint
    have hcone : intCastVec n ∈ planarCyclicMaxCone P.verts i := by
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
        (by rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i),
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact ⟨by exact_mod_cast hint.2.1.le, by exact_mod_cast hint.1.le⟩
    rw [P.mem_hullSet_iff_neg_one_le_kappa, P.kappa_eq_coneKappa hcone, coneKappa_def]
    have hVQ : (0 : ℚ) < ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) :=
      Int.cast_pos.mpr (P.det_pos i)
    have hq : (-1 : ℚ) ≤ -((finTwoDet n u₂ + finTwoDet u₁ n : ℤ) : ℚ) /
        ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) := by
      rw [le_div_iff₀ hVQ]
      have hle : ((finTwoDet n u₂ + finTwoDet u₁ n : ℤ) : ℚ) ≤
          ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) :=
        Int.cast_le.mpr hint.2.2.le
      linarith
    exact_mod_cast hq
  rw [hfilter]
  have hsum_eq : ∑ n ∈ coneTriangleInteriorPts u₁ u₂, (P.kappa (toEuclid (intCastVec n)) + 1) ^ 2 =
      ((∑ n ∈ coneTriangleInteriorPts u₁ u₂, (coneKappa u₁ u₂ n + 1) ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mem_coneTriangleInteriorPts_iff (P.det_pos i), isInConeTriangleInterior_iff] at hn
    have hcone : intCastVec n ∈ planarCyclicMaxCone P.verts i := by
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
        (by rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i),
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact ⟨by exact_mod_cast hn.2.1.le, by exact_mod_cast hn.1.le⟩
    rw [P.kappa_eq_coneKappa hcone]
    push_cast; rfl
  rw [hsum_eq]
  have hrat : (12 : ℚ) * ∑ n ∈ coneTriangleInteriorPts u₁ u₂, (coneKappa u₁ u₂ n + 1) ^ 2 =
      S.complementNvol + S.dualTrianglesNvol := by
    rw [twelve_mul_sum_coneTriangleInteriorPts_eq (P.prim i) (P.prim (cyclicNext i)) (P.det_pos i),
      hV_eq, Int.cast_natCast]
    exact ConeSail.coneLHS_eq_rhs_of_sail V (P.prim i) (P.prim (cyclicNext i)) S hV_eq
  have hreal : (12 : ℝ) *
      ((∑ n ∈ coneTriangleInteriorPts u₁ u₂, (coneKappa u₁ u₂ n + 1) ^ 2 : ℚ) : ℝ) =
      ((S.complementNvol + S.dualTrianglesNvol : ℚ) : ℝ) := by
    exact_mod_cast hrat
  rw [hreal, Rat.cast_add, two_mul_volume_real_coneComplementSet S,
    ConeSail.dualTrianglesNvol_def, Rat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · exact (two_mul_volume_real_ratTriangleSet _ _ _).symm
  · simp

end LdpPoly

/-- **Introduction & Main Theorem (`pezzo12`) on an arbitrary planar lattice polytope**:
if `Δ ⊆ EuclideanSpace ℝ (Fin 2)` is a lattice polytope (`AlgebraicGeometry.IsLatticePolytope Δ`)
with `0 ∈ interior Δ` whose extreme points are primitive lattice vectors, and
`S : Finset (Fin 2 → ℤ)` enumerates the lattice points of `Δ`
(`n ∈ S ↔ intToEuclidean 2 n ∈ Δ`), then
`6 * ∑ n ∈ S, (P.kappa (intToEuclidean 2 n) + 1) ^ 2 = volume.real Δ + volume.real (batyrevPolar Δ)`
for an LDP polygon `P` with `P.hullSet = Δ`, and
`12 ≤ 2 * volume.real Δ + 2 * volume.real (batyrevPolar Δ)` with equality iff
`AlgebraicGeometry.IsReflexivePolytope Δ`. -/
theorem six_mul_sum_kappa_sq_of_latticePolytope {Δ : Set (EuclideanSpace ℝ (Fin 2))}
    (hlat : AlgebraicGeometry.IsLatticePolytope Δ)
    (hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Δ)
    (hprim : ∀ x ∈ Δ.extremePoints ℝ,
      ∃ v : Fin 2 → ℤ, AlgebraicGeometry.intToEuclidean 2 v = x ∧ TauCeti.IsPrimitive v)
    (S : Finset (Fin 2 → ℤ))
    (hS : ∀ n : Fin 2 → ℤ, n ∈ S ↔ AlgebraicGeometry.intToEuclidean 2 n ∈ Δ) :
    ∃ P : LdpPoly, P.hullSet = Δ ∧
      6 * ∑ n ∈ S, (P.kappa (AlgebraicGeometry.intToEuclidean 2 n) + 1) ^ 2 =
        MeasureTheory.volume.real Δ +
          MeasureTheory.volume.real (AlgebraicGeometry.batyrevPolar Δ) ∧
      (12 : ℝ) ≤ 2 * MeasureTheory.volume.real Δ +
        2 * MeasureTheory.volume.real (AlgebraicGeometry.batyrevPolar Δ) ∧
      (2 * MeasureTheory.volume.real Δ +
        2 * MeasureTheory.volume.real (AlgebraicGeometry.batyrevPolar Δ) = 12 ↔
          AlgebraicGeometry.IsReflexivePolytope Δ) := by
  obtain ⟨P, rfl⟩ := exists_ldpPoly_of_latticePolytope hlat hzero hprim
  have hS_eq : S = P.latticePointsFinset := by
    ext n
    rw [hS n, P.mem_latticePointsFinset_iff, toEuclid_intCastVec_eq_intToEuclidean]
  have hvol :
      2 * MeasureTheory.volume.real P.hullSet +
        2 * MeasureTheory.volume.real (AlgebraicGeometry.batyrevPolar P.hullSet) =
      ((P.nvol + P.dualNvol : ℚ) : ℝ) := by
    rw [← P.dualSet_eq_batyrevPolar, Rat.cast_add, P.nvol_eq_two_mul_volume_real,
      P.dualNvol_eq_two_mul_volume_real]
  refine ⟨P, rfl, ?_, ?_, ?_⟩
  · rw [hS_eq, ← P.dualSet_eq_batyrevPolar]
    simpa [toEuclid_intCastVec_eq_intToEuclidean] using P.six_mul_sum_kappa_sq_eq_area_add_dualArea
  · rw [hvol]
    exact_mod_cast P.twelve_le_nvol_add_dualNvol
  · rw [hvol, ← P.isReflexive_iff_isReflexivePolytope,
      ← P.nvol_add_dualNvol_eq_twelve_iff_isReflexive]
    exact_mod_cast Iff.rfl

/-! ### 3. Concrete verification of Example `ex1` and the Section 3 dual-chain example -/

/-- **Example `ex1`**: the LDP triangle `Δ = conv((0, -1), (3, 2), (-1, 2))` (counterclockwise). -/
def example1Poly : LdpPoly where
  c := 3
  hc := le_rfl
  verts := ![![0, -1], ![3, 2], ![-1, 2]]
  prim := fun i ↦ by
    fin_cases i
    · refine isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨by decide, fun d hd ↦ ?_⟩
      have h1 : (d : ℤ) ∣ -1 := hd 1
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp h1))
    · refine isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨by decide, fun d hd ↦ ?_⟩
      have h0 : (d : ℤ) ∣ 3 := hd 0
      have h1 : (d : ℤ) ∣ 2 := hd 1
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp (show (d : ℤ) ∣ 3 - 2 from dvd_sub h0 h1))
    · refine isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨by decide, fun d hd ↦ ?_⟩
      have h0 : (d : ℤ) ∣ -1 := hd 0
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp h0))
  det_pos := fun i ↦ by fin_cases i <;> decide
  strictConvex := fun i k hki hkn ↦ by
    have h01 : cyclicNext (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
      Fin.ext (by simp [cyclicNext_val])
    have h12 : cyclicNext (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ :=
      Fin.ext (by simp [cyclicNext_val])
    have h20 : cyclicNext (⟨2, by decide⟩ : Fin 3) = ⟨0, by decide⟩ :=
      Fin.ext (by simp [cyclicNext_val])
    fin_cases i <;> fin_cases k
    · exact absurd rfl hki
    · exact absurd h01.symm hkn
    · decide
    · decide
    · exact absurd rfl hki
    · exact absurd h12.symm hkn
    · exact absurd h20.symm hkn
    · decide
    · exact absurd rfl hki

/-- Example `ex1` explicit dual vertices, normalized volumes, and identity values:
`m_{σ_0} = (-1, 1)`, `m_{σ_1} = (0, -1/2)`, `m_{σ_2} = (3, 1)`,
`v(Δ) = 12`, `v(Δ^*) = 6`, `v(Δ) + v(Δ^*) = 18`, and `Δ` is not reflexive. -/
theorem example1_values :
    example1Poly.dualVert ⟨0, by decide⟩ = ![-1, 1] ∧
    example1Poly.dualVert ⟨1, by decide⟩ = ![0, (-1 : ℚ) / 2] ∧
    example1Poly.dualVert ⟨2, by decide⟩ = ![3, 1] ∧
    example1Poly.nvol = 12 ∧
    example1Poly.dualNvol = 6 ∧
    12 * ∑ n ∈ example1Poly.latticePointsFinset,
        (example1Poly.kappa (toEuclid (intCastVec n)) + 1) ^ 2 = 18 ∧
    ¬example1Poly.IsReflexive := by
  have hd0 : example1Poly.dualVert ⟨0, by decide⟩ = ![-1, 1] := by
    rw [LdpPoly.dualVert_def]
    change coneDual (![0, -1] : Fin 2 → ℤ) ![3, 2] = ![-1, 1]
    ext k; fin_cases k <;> norm_num [coneDual_def, smoothPairDual_def, finTwoDet_apply]
  have hd1 : example1Poly.dualVert ⟨1, by decide⟩ = ![0, (-1 : ℚ) / 2] := by
    rw [LdpPoly.dualVert_def]
    change coneDual (![3, 2] : Fin 2 → ℤ) ![-1, 2] = ![0, (-1 : ℚ) / 2]
    ext k; fin_cases k <;> norm_num [coneDual_def, smoothPairDual_def, finTwoDet_apply]
  have hd2 : example1Poly.dualVert ⟨2, by decide⟩ = ![3, 1] := by
    rw [LdpPoly.dualVert_def]
    change coneDual (![-1, 2] : Fin 2 → ℤ) ![0, -1] = ![3, 1]
    ext k; fin_cases k <;> norm_num [coneDual_def, smoothPairDual_def, finTwoDet_apply]
  have hnv : example1Poly.nvol = 12 := by
    rw [LdpPoly.nvol_def]
    change (∑ i : Fin 3, ((finTwoDet (example1Poly.verts i)
      (example1Poly.verts (cyclicNext i)) : ℤ) : ℚ)) = 12
    rw [Fin.sum_univ_three]
    change ((finTwoDet (![0, -1] : Fin 2 → ℤ) ![3, 2] : ℤ) : ℚ) +
      ((finTwoDet (![3, 2] : Fin 2 → ℤ) ![-1, 2] : ℤ) : ℚ) +
      ((finTwoDet (![-1, 2] : Fin 2 → ℤ) ![0, -1] : ℤ) : ℚ) = 12
    norm_num [finTwoDet_apply]
  have hdnv : example1Poly.dualNvol = 6 := by
    rw [LdpPoly.dualNvol_def]
    change (∑ i : Fin 3, finTwoDet (example1Poly.dualVert i)
      (example1Poly.dualVert (cyclicNext i))) = 6
    rw [Fin.sum_univ_three]
    change finTwoDet (example1Poly.dualVert ⟨0, by decide⟩) (example1Poly.dualVert ⟨1, by decide⟩) +
      finTwoDet (example1Poly.dualVert ⟨1, by decide⟩) (example1Poly.dualVert ⟨2, by decide⟩) +
      finTwoDet (example1Poly.dualVert ⟨2, by decide⟩) (example1Poly.dualVert ⟨0, by decide⟩) = 6
    rw [hd0, hd1, hd2]
    norm_num [finTwoDet_apply]
  refine ⟨hd0, hd1, hd2, hnv, hdnv, ?_, ?_⟩
  · rw [example1Poly.twelve_mul_sum_kappa_sq_eq_nvol_add_dualNvol, hnv, hdnv]; norm_num
  · rw [← example1Poly.nvol_add_dualNvol_eq_twelve_iff_isReflexive, hnv, hdnv]; norm_num

/-- The minimal sail of cone `0` of `example1Poly` (`u₁ = (0, -1)`, `u₂ = (3, 2)`, `V = 3`):
all `4` sail points `(3, 2), (2, 1), (1, 0), (0, -1)` lie on the edge `conv((0, -1), (3, 2))`,
so `k₀ = 3` and all dual vectors equal `m_{σ_0} = (-1, 1)`. -/
def example1Cone0Sail : ConeSail ![0, -1] ![3, 2] where
  k := 3
  hk := by decide
  pts := ![![3, 2], ![2, 1], ![1, 0], ![0, -1]]
  pts_zero := rfl
  pts_last := rfl
  unimodular := fun i ↦ by fin_cases i <;> decide
  convex := fun i hi ↦ by
    match i with
    | 0 => decide +revert
    | 1 => decide +revert
    | n + 2 => omega

/-- Explicit sail family for `example1Poly` (`k₀ = 3`, `k₁ = 3` from `example2Sail`, `k₂ = 1`),
giving total refined ray count `7` (`2` collinear rays on edge `0` have `det = 0`, and the `5`
non-collinear dual edges have determinants `4 + 2 - 1 - 1 + 1 = 5 = 6 - 0.5 - 0.5`). -/
def example1SailFamily : example1Poly.SailFamily := fun i ↦
  match i with
  | ⟨0, _⟩ => example1Cone0Sail
  | ⟨1, _⟩ => ConeSail.example2Sail
  | ⟨2, _⟩ => ConeSail.ofUnimodular (by decide +revert)

/-- Verification of the Section 3 dual-chain example for `example1Poly`:
the refined fan `Σ_{Δ_sails}` has `7` rays (`k₀ = 3, k₁ = 3, k₂ = 1`),
`∑ v(conv[m_σ, i]) = 1` (`0 + 1 + 0`), `∑ det(τ^*) = 5 = 6 - 1 = v(Δ^*) - ∑ v(conv[m_σ, i])`,
and `12 = 6 + 7 - 1` (Equations `eq:sumdualvol` and `eq:diff1`). -/
theorem example1_dualChain_values :
    example1Poly.refinedRayCount example1SailFamily = 7 ∧
    (∑ i : Fin example1Poly.c, (example1SailFamily i).dualTrianglesNvol) = 1 ∧
    (∑ t : Fin (example1Poly.refinedRayCount example1SailFamily),
      ((finTwoDet (smoothConeDual (example1Poly.refinedRays example1SailFamily) (cyclicPrev t))
        (smoothConeDual (example1Poly.refinedRays example1SailFamily) t) : ℤ) : ℚ)) = 5 := by
  have hk : example1Poly.refinedRayCount example1SailFamily = 7 := by
    rw [LdpPoly.refinedRayCount_def]
    change ∑ i : Fin 3, (example1SailFamily i).k = 7
    rw [Fin.sum_univ_three]
    change (example1SailFamily ⟨0, by decide⟩).k +
      (example1SailFamily ⟨1, by decide⟩).k +
      (example1SailFamily ⟨2, by decide⟩).k = 7
    rfl
  have hdt : (∑ i : Fin example1Poly.c, (example1SailFamily i).dualTrianglesNvol) = 1 := by
    change ∑ i : Fin 3, (example1SailFamily i).dualTrianglesNvol = 1
    rw [Fin.sum_univ_three]
    have h0 : (example1SailFamily ⟨0, by decide⟩).dualTrianglesNvol = 0 := by
      change example1Cone0Sail.dualTrianglesNvol = 0
      rw [ConeSail.dualTrianglesNvol_eq_signed, ConeSail.signedDualTrianglesNvol_def]
      change (∑ i ∈ Finset.range 2,
        if hi : i + 1 < example1Cone0Sail.k then
          finTwoDet
            (intToRatVec (example1Cone0Sail.dualVec ⟨i, by omega⟩) - coneDual ![0, -1] ![3, 2])
            (intToRatVec (example1Cone0Sail.dualVec ⟨i + 1, hi⟩) - coneDual ![0, -1] ![3, 2])
        else 0) = 0
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h01 : (1 : ℕ) < example1Cone0Sail.k := by decide
      have h12 : (2 : ℕ) < example1Cone0Sail.k := by decide
      have hd0 : example1Cone0Sail.dualVec ⟨0, by decide⟩ = ![-1, 1] := by
        ext k; fin_cases k <;> decide
      have hd1 : example1Cone0Sail.dualVec ⟨1, by decide⟩ = ![-1, 1] := by
        ext k; fin_cases k <;> decide
      have hd2 : example1Cone0Sail.dualVec ⟨2, by decide⟩ = ![-1, 1] := by
        ext k; fin_cases k <;> decide
      rw [dite_eq_left h01, dite_eq_left h12, hd0, hd1, hd2, finTwoDet_self, add_zero]
    have h1 : (example1SailFamily ⟨1, by decide⟩).dualTrianglesNvol = 1 :=
      ConeSail.example2_values.2.2.2.2.2
    have h2 : (example1SailFamily ⟨2, by decide⟩).dualTrianglesNvol = 0 := by
      rw [ConeSail.dualTrianglesNvol_def]; rfl
    change (example1SailFamily ⟨0, by decide⟩).dualTrianglesNvol +
      (example1SailFamily ⟨1, by decide⟩).dualTrianglesNvol +
      (example1SailFamily ⟨2, by decide⟩).dualTrianglesNvol = 1
    rw [h0, h1, h2]; norm_num
  refine ⟨hk, hdt, ?_⟩
  rw [example1Poly.sum_refined_det_eq_dualNvol_sub example1SailFamily,
    example1_values.2.2.2.2.1, hdt]
  norm_num

end Papers.arxiv_2309_02339
