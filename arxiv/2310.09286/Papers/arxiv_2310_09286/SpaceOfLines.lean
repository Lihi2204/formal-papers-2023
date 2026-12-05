module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.TreeAndBoundary

/-!
# The Space of Lines in the 3-Regular Tree, Cylinder $\pi$-System, and Automorphisms

This module constructs the space $\mathbb{L}$ of lines (bi-infinite geodesics) in the rooted
$3$-regular tree $\mathbb{T}$, proves Claim 1 (`\label{claimpisystem}`) that the hitting-pair
cylinders $\langle x, y \rangle$ ($x \neq y$) together with $\emptyset$ form a $\pi$-system
generating the Borel $\sigma$-algebra on $\mathbb{L}$, and establishes the continuous and
measurable action of graph automorphisms $\phi : \mathbb{T} \simeq_g \mathbb{T}$ on $\mathbb{L}$.

## Main declarations

- `Papers.«arxiv-2310.09286».OffDiagBoundary3`, `Papers.«arxiv-2310.09286».Line3`,
  `Papers.«arxiv-2310.09286».lineOfRays`: off-diagonal boundary pairs
  $(\partial\mathbb{T} \times \partial\mathbb{T}) \setminus \Delta$, the quotient space of lines
  $\mathbb{L}$ with its final topology and Borel $\sigma$-algebra, and the 2-to-1 surjection
  $\Lambda$.
- `Papers.«arxiv-2310.09286».lineVerts`, `Papers.«arxiv-2310.09286».IsBiInfiniteGeodesic`,
  `Papers.«arxiv-2310.09286».exists_biInfiniteGeodesic_lineVerts`,
  `Papers.«arxiv-2310.09286».line_ext_of_lineVerts`: vertex trace of a line, characterization via
  bi-infinite geodesics $(x_n)_{n \in \mathbb{Z}}$, and extensionality by vertex sets.
- `Papers.«arxiv-2310.09286».lineHitsSet`, `Papers.«arxiv-2310.09286».linePasses`,
  `Papers.«arxiv-2310.09286».linePassesBoth`, `Papers.«arxiv-2310.09286».lineCylinderSystem`,
  `Papers.«arxiv-2310.09286».isPiSystem_lineCylinderSystem`,
  `Papers.«arxiv-2310.09286».borel_eq_generateFrom_lineCylinderSystem`: hitting sets
  $\langle S \rangle$, $\langle x \rangle$, $\langle x, y \rangle$, and Claim 1
  (`\label{claimpisystem}`).
- `Papers.«arxiv-2310.09286».autLine`, `Papers.«arxiv-2310.09286».autLine_lineVerts`,
  `Papers.«arxiv-2310.09286».autLine_preimage_linePassesBoth`: action of tree automorphisms on
  $\mathbb{L}$.

## Source correspondence

- `3_1.tex`, Section 1 (`\label{sec:mu}`):
  - Lines as traces of bi-infinite geodesics, two-to-one map $\Lambda$, final topology on
    $\mathbb{L}$, automorphism action, hitting sets $\langle S \rangle, \langle x \rangle,
    \langle x, y \rangle$, and Claim 1 (`\label{claimpisystem}`).

-/

@[expose] public section

open MeasureTheory SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2310_09286

/-! ### 1. Off-Diagonal Boundary Pairs and the Space of Lines $\mathbb{L}$ -/

section LineSpaceDefs

/-- Off-diagonal pairs of distinct boundary rays $(\partial\mathbb{T} \times \partial\mathbb{T})
\setminus \Delta$. -/
abbrev OffDiagBoundary3 : Type := {p : Boundary3 × Boundary3 // p.1 ≠ p.2}

/-- Swapping the two endpoints of an off-diagonal pair of boundary rays. -/
def swapRays (p : OffDiagBoundary3) : OffDiagBoundary3 :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

@[simp]
theorem swapRays_swapRays (p : OffDiagBoundary3) : swapRays (swapRays p) = p := by
  ext <;> rfl

/-- The equivalence relation on `OffDiagBoundary3` identifying `(ξ, η)` with `(η, ξ)`. -/
def lineSetoid : Setoid OffDiagBoundary3 where
  r p q := p = q ∨ p = swapRays q
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (swapRays_swapRays _).symm
      trans := by
        rintro p q r (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (swapRays_swapRays _) }

/-- The space $\mathbb{L}$ of lines in $\mathbb{T}$, realized as the quotient of
$(\partial\mathbb{T} \times \partial\mathbb{T}) \setminus \Delta$ by endpoint swap,
endowed with the final topology of $\Lambda$ and its Borel $\sigma$-algebra. -/
def Line3 : Type := Quotient lineSetoid

/-- Final topology on `Line3` induced by `Quotient.mk lineSetoid`. -/
instance instTopologicalSpaceLine3 : TopologicalSpace Line3 :=
  inferInstanceAs (TopologicalSpace (Quotient lineSetoid))

/-- Borel measurable structure on `Line3`. -/
instance instMeasurableSpaceLine3 : MeasurableSpace Line3 :=
  borel Line3

/-- `Line3` is a Borel space. -/
instance instBorelSpaceLine3 : BorelSpace Line3 :=
  ⟨rfl⟩

/-- The surjective two-to-one endpoint map $\Lambda : (\partial\mathbb{T} \times \partial\mathbb{T})
\setminus \Delta \to \mathbb{L}$. -/
def lineOfRays (p : OffDiagBoundary3) : Line3 :=
  Quotient.mk lineSetoid p

/-- `lineOfRays` is continuous by definition of the final (quotient) topology. -/
theorem continuous_lineOfRays : Continuous lineOfRays :=
  continuous_quotient_mk'

/-- `lineOfRays` is Borel measurable. -/
theorem measurable_lineOfRays : Measurable lineOfRays :=
  continuous_lineOfRays.measurable

/-- `lineOfRays` is surjective. -/
theorem surjective_lineOfRays : Function.Surjective lineOfRays :=
  Quotient.mk_surjective

/-- `lineOfRays` identifies swapped pairs `(ξ, η)` and `(η, ξ)`. -/
@[simp]
theorem lineOfRays_swapRays (p : OffDiagBoundary3) : lineOfRays (swapRays p) = lineOfRays p :=
  Quotient.sound (Or.inr rfl)

/-- Two off-diagonal ray pairs map to the same line iff they are equal or swapped. -/
theorem lineOfRays_eq_iff (p q : OffDiagBoundary3) :
    lineOfRays p = lineOfRays q ↔ p = q ∨ p = swapRays q :=
  Quotient.eq

/-- A subset $U \subseteq \mathbb{L}$ is open iff its preimage under `lineOfRays` is open. -/
theorem isOpen_line3_iff {U : Set Line3} : IsOpen U ↔ IsOpen (lineOfRays ⁻¹' U) :=
  isOpen_coinduced

/-- A subset $F \subseteq \mathbb{L}$ is closed iff its preimage under `lineOfRays` is closed. -/
theorem isClosed_line3_iff {F : Set Line3} : IsClosed F ↔ IsClosed (lineOfRays ⁻¹' F) :=
  isClosed_coinduced

end LineSpaceDefs

/-! ### 2. Vertex Set of a Line, Bi-Infinite Geodesics, and Extensionality -/

section LineGeometry

/-- Raw vertex trace of an off-diagonal ray pair `(ξ, η)`. -/
def rawLineVerts (p : OffDiagBoundary3) : Set Tree3 :=
  {v : Tree3 | ∃ k ≥ rayMeetDepth p.1.1 p.1.2, v = p.1.1 k ∨ v = p.1.2 k}

theorem rawLineVerts_swapRays (p : OffDiagBoundary3) :
    rawLineVerts (swapRays p) = rawLineVerts p := by
  ext v
  simp only [rawLineVerts, swapRays, rayMeetDepth_symm, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨k, hk, h | h⟩
  · exact ⟨k, hk, Or.inr h⟩
  · exact ⟨k, hk, Or.inl h⟩
  · exact ⟨k, hk, Or.inr h⟩
  · exact ⟨k, hk, Or.inl h⟩

/-- The set of vertices in $\mathbb{T}$ belonging to a line $\ell \in \mathbb{L}$. -/
noncomputable def lineVerts (ℓ : Line3) : Set Tree3 :=
  Quotient.lift rawLineVerts (by
    rintro p q (rfl | rfl)
    · rfl
    · exact rawLineVerts_swapRays q) ℓ

@[simp]
theorem mem_lineVerts_lineOfRays_iff {p : OffDiagBoundary3} {v : Tree3} :
    v ∈ lineVerts (lineOfRays p) ↔
      ∃ k ≥ rayMeetDepth p.1.1 p.1.2, v = p.1.1 k ∨ v = p.1.2 k :=
  Iff.rfl

/-- Characterization of `v ∈ lineVerts (lineOfRays p)` via `RayPasses` and `rayMeetDepth`. -/
theorem mem_lineVerts_lineOfRays_iff_rayPasses {p : OffDiagBoundary3} {v : Tree3} :
    v ∈ lineVerts (lineOfRays p) ↔
      (RayPasses p.1.1 v ∨ RayPasses p.1.2 v) ∧
        rayMeetDepth p.1.1 p.1.2 ≤ tree3.dist root3 v := by
  rw [mem_lineVerts_lineOfRays_iff]
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩
    · rw [← vertexLength_root3, p.1.1.vertexLength_apply]
      refine ⟨Or.inl ?_, hk⟩
      rw [rayPasses_iff, ← vertexLength_root3, p.1.1.vertexLength_apply]
    · rw [← vertexLength_root3, p.1.2.vertexLength_apply]
      refine ⟨Or.inr ?_, hk⟩
      rw [rayPasses_iff, ← vertexLength_root3, p.1.2.vertexLength_apply]
  · rintro ⟨h1 | h2, hk⟩
    · exact ⟨tree3.dist root3 v, hk, Or.inl ((rayPasses_iff p.1.1 v).mp h1).symm⟩
    · exact ⟨tree3.dist root3 v, hk, Or.inr ((rayPasses_iff p.1.2 v).mp h2).symm⟩

/-- Two lines with the exact same vertex set are equal. -/
theorem line_ext_of_lineVerts {ℓ₁ ℓ₂ : Line3} (h : lineVerts ℓ₁ = lineVerts ℓ₂) : ℓ₁ = ℓ₂ := by
  induction ℓ₁ using Quotient.inductionOn with
  | h p =>
    induction ℓ₂ using Quotient.inductionOn with
    | h q =>
      change lineOfRays p = lineOfRays q
      change lineVerts (lineOfRays p) = lineVerts (lineOfRays q) at h
      rw [lineOfRays_eq_iff]
      set N := max (rayMeetDepth p.1.1 p.1.2) (rayMeetDepth q.1.1 q.1.2) + 1
      have hmem1 (k : ℕ) (hk : N ≤ k) : p.1.1 k = q.1.1 k ∨ p.1.1 k = q.1.2 k := by
        have hp : p.1.1 k ∈ lineVerts (lineOfRays p) := ⟨k, by omega, Or.inl rfl⟩
        rw [h, mem_lineVerts_lineOfRays_iff] at hp
        obtain ⟨m, _, hm1 | hm2⟩ := hp
        · have hkm : k = m := by
            have := congrArg (tree3.vertexLength root3) hm1
            rw [p.1.1.vertexLength_apply, q.1.1.vertexLength_apply] at this
            exact this
          exact Or.inl (hkm ▸ hm1)
        · have hkm : k = m := by
            have := congrArg (tree3.vertexLength root3) hm2
            rw [p.1.1.vertexLength_apply, q.1.2.vertexLength_apply] at this
            exact this
          exact Or.inr (hkm ▸ hm2)
      have hmem2 (k : ℕ) (hk : N ≤ k) : p.1.2 k = q.1.1 k ∨ p.1.2 k = q.1.2 k := by
        have hp : p.1.2 k ∈ lineVerts (lineOfRays p) := ⟨k, by omega, Or.inr rfl⟩
        rw [h, mem_lineVerts_lineOfRays_iff] at hp
        obtain ⟨m, _, hm1 | hm2⟩ := hp
        · have hkm : k = m := by
            have := congrArg (tree3.vertexLength root3) hm1
            rw [p.1.2.vertexLength_apply, q.1.1.vertexLength_apply] at this
            exact this
          exact Or.inl (hkm ▸ hm1)
        · have hkm : k = m := by
            have := congrArg (tree3.vertexLength root3) hm2
            rw [p.1.2.vertexLength_apply, q.1.2.vertexLength_apply] at this
            exact this
          exact Or.inr (hkm ▸ hm2)
      have hq1_ne_q2 : ∀ k ≥ N, q.1.1 k ≠ q.1.2 k := fun k hk heq ↦
        rayMeetDepth_spec q.2 (q.1.1.eq_of_apply_eq q.1.2 (by omega) heq)
      have hp1_ne_p2 : ∀ k ≥ N, p.1.1 k ≠ p.1.2 k := fun k hk heq ↦
        rayMeetDepth_spec p.2 (p.1.1.eq_of_apply_eq p.1.2 (by omega) heq)
      rcases hmem1 N le_rfl with hN1 | hN1
      · have hp1_eq : p.1.1 = q.1.1 := by
          ext m
          rcases le_or_gt N m with hm | hm
          · rcases hmem1 m hm with h1 | h2
            · exact h1
            · exfalso
              have hN_eq : p.1.1 N = q.1.2 N := p.1.1.eq_of_apply_eq q.1.2 hm h2
              exact hq1_ne_q2 N le_rfl (hN1.symm.trans hN_eq)
          · exact p.1.1.eq_of_apply_eq q.1.1 hm.le hN1
        have hp2_eq : p.1.2 = q.1.2 := by
          ext m
          rcases le_or_gt N m with hm | hm
          · rcases hmem2 m hm with h1 | h2
            · exfalso
              rw [hp1_eq] at hp1_ne_p2
              exact hp1_ne_p2 m hm h1.symm
            · exact h2
          · rcases hmem2 N le_rfl with hN2 | hN2
            · exfalso
              rw [hp1_eq] at hp1_ne_p2
              exact hp1_ne_p2 N le_rfl hN2.symm
            · exact p.1.2.eq_of_apply_eq q.1.2 hm.le hN2
        exact Or.inl (Subtype.ext (Prod.ext hp1_eq hp2_eq))
      · have hp1_eq : p.1.1 = q.1.2 := by
          ext m
          rcases le_or_gt N m with hm | hm
          · rcases hmem1 m hm with h1 | h2
            · exfalso
              have hN_eq : p.1.1 N = q.1.1 N := p.1.1.eq_of_apply_eq q.1.1 hm h1
              exact hq1_ne_q2 N le_rfl (hN_eq.symm.trans hN1)
            · exact h2
          · exact p.1.1.eq_of_apply_eq q.1.2 hm.le hN1
        have hp2_eq : p.1.2 = q.1.1 := by
          ext m
          rcases le_or_gt N m with hm | hm
          · rcases hmem2 m hm with h1 | h2
            · exact h1
            · exfalso
              rw [hp1_eq] at hp1_ne_p2
              exact hp1_ne_p2 m hm h2.symm
          · rcases hmem2 N le_rfl with hN2 | hN2
            · exact p.1.2.eq_of_apply_eq q.1.1 hm.le hN2
            · exfalso
              rw [hp1_eq] at hp1_ne_p2
              exact hp1_ne_p2 N le_rfl hN2.symm
        exact Or.inr (Subtype.ext (Prod.ext hp1_eq hp2_eq))

/-- A bi-infinite geodesic path $(x_n)_{n \in \mathbb{Z}}$ in $\mathbb{T}$, satisfying
$d(x_m, x_n) = |m - n|$ for all $m, n \in \mathbb{Z}$. -/
def IsBiInfiniteGeodesic (x : ℤ → Tree3) : Prop :=
  ∀ m n : ℤ, tree3.dist (x m) (x n) = (m - n).natAbs

/-- Every line $\ell \in \mathbb{L}$ is the trace $\{x_n : n \in \mathbb{Z}\}$ of a bi-infinite
geodesic $(x_n)_{n \in \mathbb{Z}}$ in $\mathbb{T}$. -/
theorem exists_biInfiniteGeodesic_lineVerts (ℓ : Line3) :
    ∃ x : ℤ → Tree3, IsBiInfiniteGeodesic x ∧ lineVerts ℓ = Set.range x := by
  induction ℓ using Quotient.inductionOn with
  | h p =>
    change ∃ x : ℤ → Tree3, IsBiInfiniteGeodesic x ∧ lineVerts (lineOfRays p) = Set.range x
    let ξ := p.1.1
    let η := p.1.2
    let d := rayMeetDepth ξ η
    have hd_def : d = rayMeetDepth p.1.1 p.1.2 := rfl
    let x : ℤ → Tree3 := fun n ↦ if 0 ≤ n then ξ (d + n.natAbs) else η (d + n.natAbs)
    have hx_nonneg (a : ℕ) : x (a : ℤ) = ξ (d + a) := by
      simp [x, Int.natAbs_natCast]
    have hx_neg (a : ℕ) (ha : 0 < a) : x (-(a : ℤ)) = η (d + a) := by
      dsimp only [x]
      rw [ite_eq_right (fun h ↦ by omega)]
      simp [Int.natAbs_neg, Int.natAbs_natCast]
    have hdist_one_side (ζ : Boundary3) (a b : ℕ) :
        tree3.dist (ζ (d + a)) (ζ (d + b)) = ((a : ℤ) - (b : ℤ)).natAbs := by
      wlog hab : a ≤ b generalizing a b
      · rw [SimpleGraph.dist_comm (G := tree3)]
        have hsub : ((a : ℤ) - (b : ℤ)).natAbs = ((b : ℤ) - (a : ℤ)).natAbs := by omega
        rw [hsub]
        exact this b a (Nat.le_of_not_ge hab)
      have hanc : isTree_tree3.IsAncestor root3 (ζ (d + a)) (ζ (d + b)) :=
        ζ.isAncestor_apply_of_le (by omega)
      have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc
      rw [← vertexLength_root3, ← vertexLength_root3, ζ.vertexLength_apply,
        ζ.vertexLength_apply] at hadd
      omega
    have hdist_two_sides (a b : ℕ) :
        tree3.dist (ξ (d + a)) (η (d + b)) = a + b := by
      let w := rayMeetVertex ξ η
      have hw_ξ : w = ξ d := rfl
      have hw_η : w = η d := ray_eq_of_le_rayMeetDepth le_rfl
      have hanc_ξ : isTree_tree3.IsAncestor root3 w (ξ (d + a)) := by
        rw [hw_ξ]
        exact ξ.isAncestor_apply_of_le (Nat.le_add_right d a)
      have hanc_η : isTree_tree3.IsAncestor root3 w (η (d + b)) := by
        rw [hw_η]
        exact η.isAncestor_apply_of_le (Nat.le_add_right d b)
      have hd_ξ : tree3.dist root3 w + tree3.dist w (ξ (d + a)) = tree3.dist root3 (ξ (d + a)) :=
        isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc_ξ
      have hd_η : tree3.dist root3 w + tree3.dist w (η (d + b)) = tree3.dist root3 (η (d + b)) :=
        isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc_η
      rw [dist_root3_rayMeetVertex, ← vertexLength_root3, ξ.vertexLength_apply] at hd_ξ
      rw [dist_root3_rayMeetVertex, ← vertexLength_root3, η.vertexLength_apply] at hd_η
      by_cases ha : a = 0
      · subst ha
        rw [Nat.add_zero, ← hw_ξ]
        omega
      by_cases hb : b = 0
      · subst hb
        rw [Nat.add_zero, ← hw_η, SimpleGraph.dist_comm (G := tree3)]
        omega
      have hnot1 : ¬ isTree_tree3.IsAncestor root3 (ξ (d + a)) (η (d + b)) := by
        intro hanc
        have hstep := η.eq_of_isAncestor_apply hanc
        rw [ξ.vertexLength_apply] at hstep
        exact rayMeetDepth_spec p.2 (ξ.eq_of_apply_eq η (by rw [← hd_def]; omega) hstep)
      have hnot2 : ¬ isTree_tree3.IsAncestor root3 (η (d + b)) (ξ (d + a)) := by
        intro hanc
        have hstep := ξ.eq_of_isAncestor_apply hanc
        rw [η.vertexLength_apply] at hstep
        exact rayMeetDepth_spec p.2 (ξ.eq_of_apply_eq η (by rw [← hd_def]; omega) hstep.symm)
      have hpass1 : RayPasses ξ (ξ (d + a)) := by
        rw [rayPasses_iff, ← vertexLength_root3, ξ.vertexLength_apply]
      have hpass2 : RayPasses η (η (d + b)) := by
        rw [rayPasses_iff, ← vertexLength_root3, η.vertexLength_apply]
      obtain ⟨_, hrel⟩ := rayMeetDepth_nonDescendant hnot1 hnot2 hpass1 hpass2
      rw [← vertexLength_root3, ξ.vertexLength_apply, ← vertexLength_root3,
        η.vertexLength_apply] at hrel
      change 2 * d + tree3.dist (ξ (d + a)) (η (d + b)) = (d + a) + (d + b) at hrel
      omega
    refine ⟨x, fun m n ↦ ?_, ?_⟩
    · rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
      · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm
        obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [hx_nonneg, hx_nonneg, hdist_one_side]
      · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm
        set b := n.natAbs
        have hb : 0 < b := by omega
        have hn_eq : n = -(b : ℤ) := by omega
        rw [hn_eq, hx_nonneg, hx_neg b hb, hdist_two_sides]
        omega
      · set a := m.natAbs
        have ha : 0 < a := by omega
        have hm_eq : m = -(a : ℤ) := by omega
        obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [hm_eq, hx_neg a ha, hx_nonneg, SimpleGraph.dist_comm (G := tree3), hdist_two_sides]
        omega
      · set a := m.natAbs
        set b := n.natAbs
        have ha : 0 < a := by omega
        have hb : 0 < b := by omega
        have hm_eq : m = -(a : ℤ) := by omega
        have hn_eq : n = -(b : ℤ) := by omega
        rw [hm_eq, hn_eq, hx_neg a ha, hx_neg b hb, hdist_one_side]
        omega
    · ext v
      simp only [mem_lineVerts_lineOfRays_iff, Set.mem_range]
      constructor
      · rintro ⟨k, hk, h | h⟩
        · refine ⟨((k - d : ℕ) : ℤ), ?_⟩
          rw [hx_nonneg, Nat.add_sub_of_le (by rw [← hd_def] at hk; exact hk), h]
        · by_cases hkd : k = d
          · refine ⟨0, ?_⟩
            have h0 : x 0 = ξ d := hx_nonneg 0
            rw [h0, ray_eq_of_le_rayMeetDepth le_rfl]
            exact (congrArg η hkd).symm.trans h.symm
          · refine ⟨-(((k - d : ℕ) : ℤ)), ?_⟩
            rw [hx_neg (k - d) (by rw [← hd_def] at hk; omega),
              Nat.add_sub_of_le (by rw [← hd_def] at hk; exact hk), h]
      · rintro ⟨n, rfl⟩
        rcases le_or_gt 0 n with hn | hn
        · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hn
          exact ⟨d + a, by rw [← hd_def]; exact Nat.le_add_right d a, Or.inl (hx_nonneg a)⟩
        · set a := n.natAbs
          have ha : 0 < a := by omega
          have hn_eq : n = -(a : ℤ) := by omega
          rw [hn_eq]
          exact ⟨d + a, by rw [← hd_def]; exact Nat.le_add_right d a, Or.inr (hx_neg a ha)⟩

private def geodesicSegmentWalk (x : ℤ → Tree3) (hx : IsBiInfiniteGeodesic x) (m : ℤ) :
    ∀ j : ℕ, tree3.Walk (x m) (x (m + (j : ℤ))) :=
  Nat.rec (Walk.nil.copy rfl (by simp)) fun j w ↦
    have hadj : tree3.Adj (x (m + (j : ℤ))) (x (m + ((j + 1 : ℕ) : ℤ))) := by
      rw [← tree3.dist_eq_one_iff_adj, hx]
      omega
    w.append (Walk.cons hadj Walk.nil)

private lemma geodesicSegmentWalk_zero (x : ℤ → Tree3) (hx : IsBiInfiniteGeodesic x) (m : ℤ) :
    geodesicSegmentWalk x hx m 0 = Walk.nil.copy rfl (by simp) := rfl

private lemma geodesicSegmentWalk_succ (x : ℤ → Tree3) (hx : IsBiInfiniteGeodesic x) (m : ℤ)
    (j : ℕ) :
    geodesicSegmentWalk x hx m (j + 1) =
      (geodesicSegmentWalk x hx m j).append
        (Walk.cons (by rw [← tree3.dist_eq_one_iff_adj, hx]; omega) Walk.nil) := rfl

private lemma geodesicSegmentWalk_length (x : ℤ → Tree3) (hx : IsBiInfiniteGeodesic x) (m : ℤ)
    (j : ℕ) : (geodesicSegmentWalk x hx m j).length = j := by
  induction j with
  | zero =>
    rw [geodesicSegmentWalk_zero, Walk.length_copy, Walk.length_nil]
  | succ j ih =>
    rw [geodesicSegmentWalk_succ, Walk.length_append, ih, Walk.length_cons, Walk.length_nil]

private lemma mem_geodesicSegmentWalk_support (x : ℤ → Tree3) (hx : IsBiInfiniteGeodesic x) (m : ℤ)
    (j : ℕ) {w : Tree3} (hw : w ∈ (geodesicSegmentWalk x hx m j).support) :
    ∃ r ≤ j, w = x (m + (r : ℤ)) := by
  induction j with
  | zero =>
    rw [geodesicSegmentWalk_zero, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hw
    exact ⟨0, le_rfl, by simpa using hw⟩
  | succ j ih =>
    rw [geodesicSegmentWalk_succ, Walk.support_append, List.mem_append] at hw
    rcases hw with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := ih h1
      exact ⟨r, Nat.le_succ_of_le hr, rfl⟩
    · dsimp only [Walk.support, List.tail] at h2
      rw [List.mem_singleton] at h2
      subst h2
      exact ⟨j + 1, le_rfl, rfl⟩

/-- Every segment of a bi-infinite geodesic coincides with `isTree_tree3.uniquePath`. -/
theorem uniquePath_biInfiniteGeodesic {x : ℤ → Tree3} (hx : IsBiInfiniteGeodesic x)
    {m n : ℤ} (hmn : m ≤ n) :
    ∀ w ∈ (isTree_tree3.uniquePath (x m) (x n)).support,
      ∃ r ≤ (n - m).natAbs, w = x (m + (r : ℤ)) := by
  set len := (n - m).natAbs
  have hmn_eq : m + (len : ℤ) = n := by omega
  intro w hw
  rw [← hmn_eq] at hw
  have hq_path : (geodesicSegmentWalk x hx m len).IsPath := by
    refine (geodesicSegmentWalk x hx m len).isPath_of_length_eq_dist ?_
    rw [geodesicSegmentWalk_length, hx]
    omega
  have huniq : isTree_tree3.uniquePath (x m) (x (m + (len : ℤ))) =
      geodesicSegmentWalk x hx m len :=
    (isTree_tree3.uniquePath_eq_of_isPath hq_path).symm
  rw [huniq] at hw
  exact mem_geodesicSegmentWalk_support x hx m len hw

/-- Every line is path-convex: if $u, v \in \ell$, then every vertex on the unique path between
$u$ and $v$ also lies on $\ell$. -/
theorem mem_lineVerts_of_mem_uniquePath {ℓ : Line3} {u v w : Tree3}
    (hu : u ∈ lineVerts ℓ) (hv : v ∈ lineVerts ℓ)
    (hw : w ∈ (isTree_tree3.uniquePath u v).support) : w ∈ lineVerts ℓ := by
  obtain ⟨x, hx_geo, hrange⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  rw [hrange] at hu hv ⊢
  obtain ⟨m, rfl⟩ := hu
  obtain ⟨n, rfl⟩ := hv
  wlog hmn : m ≤ n generalizing m n
  · have hw_rev : w ∈ (isTree_tree3.uniquePath (x n) (x m)).support := by
      rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq] at hw ⊢
      have h1 : tree3.dist (x n) w = tree3.dist w (x n) := SimpleGraph.dist_comm
      have h2 : tree3.dist w (x m) = tree3.dist (x m) w := SimpleGraph.dist_comm
      have h3 : tree3.dist (x n) (x m) = tree3.dist (x m) (x n) := SimpleGraph.dist_comm
      omega
    exact this n m hw_rev (by omega)
  obtain ⟨r, _, rfl⟩ := uniquePath_biInfiniteGeodesic hx_geo hmn w hw
  exact ⟨m + (r : ℤ), rfl⟩

/-- Every bi-infinite geodesic $(x_n)_{n \in \mathbb{Z}}$ is the trace of a unique line
$\ell \in \mathbb{L}$. -/
theorem existsUnique_line_of_isBiInfiniteGeodesic {x : ℤ → Tree3}
    (hx : IsBiInfiniteGeodesic x) : ∃! ℓ : Line3, lineVerts ℓ = Set.range x := by
  have hbuild : ∃ ℓ : Line3, lineVerts ℓ = Set.range x := by
    have hmin_exists : ∃ n₀ : ℤ, ∀ n : ℤ,
        tree3.dist root3 (x n₀) ≤ tree3.dist root3 (x n) := by
      let B := 2 * tree3.dist root3 (x 0) + 1
      let S := Finset.Icc (-(B : ℤ)) (B : ℤ)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      obtain ⟨n₀, _, hn₀⟩ := Finset.exists_min_image S (fun n ↦ tree3.dist root3 (x n)) hS_ne
      refine ⟨n₀, fun n ↦ ?_⟩
      by_cases hnS : n ∈ S
      · exact hn₀ n hnS
      · have htri : tree3.dist (x 0) (x n) ≤
            tree3.dist (x 0) root3 + tree3.dist root3 (x n) :=
          isTree_tree3.connected.dist_triangle
        rw [hx, SimpleGraph.dist_comm (G := tree3)] at htri
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hnS
        dsimp only [B] at hnS
        have hn₀_0 : tree3.dist root3 (x n₀) ≤ tree3.dist root3 (x 0) :=
          hn₀ 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rcases le_or_gt 0 n with hn0 | hn0 <;> omega
    obtain ⟨n₀, hn₀⟩ := hmin_exists
    set d := tree3.dist root3 (x n₀)
    let p₀ := isTree_tree3.uniquePath root3 (x n₀)
    have hp₀_len : p₀.length = d := isTree_tree3.uniquePath_length_eq_dist root3 (x n₀)
    have hp₀_end : p₀.getVert d = x n₀ := by
      rw [← hp₀_len]
      exact p₀.getVert_length
    have hchild_step : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (r : ℕ),
        isTree_tree3.IsChild root3 (x (n₀ + s * (r : ℤ)))
          (x (n₀ + s * ((r + 1 : ℕ) : ℤ))) := by
      intro s hs r
      induction r with
      | zero =>
        have hadj : tree3.Adj (x (n₀ + s * (0 : ℕ))) (x (n₀ + s * (1 : ℕ))) := by
          rw [← tree3.dist_eq_one_iff_adj, hx]
          rcases hs with rfl | rfl <;> omega
        rcases hadj.diff_dist_adj (u := root3) with heq | hplus | hminus
        · exfalso
          have hmem := isTree_tree3.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
            (isTree_tree3.uniquePath_isPath root3 (x (n₀ + s * (0 : ℕ))))
            (isTree_tree3.uniquePath_isPath root3 (x (n₀ + s * (1 : ℕ))))
            hadj
          by_cases hanc : isTree_tree3.IsAncestor root3 (x (n₀ + s * (0 : ℕ)))
              (x (n₀ + s * (1 : ℕ)))
          · have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc
            rw [tree3.dist_eq_one_iff_adj.mpr hadj] at hadd
            omega
          · have hmem' := hmem hanc
            have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hmem'
            rw [tree3.dist_eq_one_iff_adj.mpr hadj.symm] at hadd
            omega
        · exact isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by omega⟩
        · exfalso
          have htri0 : tree3.dist (x n₀) (x (n₀ + s * (1 : ℕ))) ≤
              tree3.dist (x n₀) root3 + tree3.dist root3 (x (n₀ + s * (1 : ℕ))) :=
            isTree_tree3.connected.dist_triangle
          rw [SimpleGraph.dist_comm (G := tree3) (u := x n₀) (v := root3)] at htri0
          have hmin := hn₀ (n₀ + s * (1 : ℕ))
          dsimp only [d] at hmin
          simp only [Nat.cast_zero, mul_zero, add_zero] at hminus
          rw [hx] at htri0
          rcases hs with rfl | rfl <;> omega
      | succ k ih =>
        have hadj : tree3.Adj (x (n₀ + s * ((k + 1 : ℕ) : ℤ)))
            (x (n₀ + s * ((k + 2 : ℕ) : ℤ))) := by
          rw [← tree3.dist_eq_one_iff_adj, hx]
          rcases hs with rfl | rfl <;> omega
        rcases hadj.diff_dist_adj (u := root3) with heq | hplus | hminus
        · exfalso
          have hmem := isTree_tree3.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
            (isTree_tree3.uniquePath_isPath root3 (x (n₀ + s * ((k + 1 : ℕ) : ℤ))))
            (isTree_tree3.uniquePath_isPath root3 (x (n₀ + s * ((k + 2 : ℕ) : ℤ))))
            hadj
          by_cases hanc : isTree_tree3.IsAncestor root3 (x (n₀ + s * ((k + 1 : ℕ) : ℤ)))
              (x (n₀ + s * ((k + 2 : ℕ) : ℤ)))
          · have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc
            rw [tree3.dist_eq_one_iff_adj.mpr hadj] at hadd
            omega
          · have hmem' := hmem hanc
            have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hmem'
            rw [tree3.dist_eq_one_iff_adj.mpr hadj.symm] at hadd
            omega
        · exact isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by omega⟩
        · exfalso
          have hih := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp ih).2
          have hchild2 : isTree_tree3.IsChild root3 (x (n₀ + s * ((k + 2 : ℕ) : ℤ)))
              (x (n₀ + s * ((k + 1 : ℕ) : ℤ))) :=
            isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨hadj.symm, by omega⟩
          have heq_vert := hchild2.unique_parent ih
          have hdist0 : tree3.dist (x (n₀ + s * ((k + 2 : ℕ) : ℤ)))
              (x (n₀ + s * (k : ℤ))) = 0 := by rw [heq_vert, SimpleGraph.dist_self]
          rw [hx] at hdist0
          rcases hs with rfl | rfl <;> omega
    have hside_dist : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (r : ℕ),
        tree3.dist root3 (x (n₀ + s * (r : ℤ))) = d + r := by
      intro s hs r
      induction r with
      | zero => simp [d]
      | succ r ih =>
        have hstep := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp (hchild_step s hs r)).2
        omega
    let mkRay (s : ℤ) (hs : s = 1 ∨ s = -1) : Boundary3 :=
      { toFun := fun k ↦ if k ≤ d then p₀.getVert k else x (n₀ + s * ((k - d : ℕ) : ℤ))
        zero_eq := by
          simp only [Nat.zero_le, ↓reduceIte]
          exact p₀.getVert_zero
        adj := fun k ↦ by
          by_cases hk : k + 1 ≤ d
          · have hk0 : k ≤ d := by omega
            simp only [hk0, ↓reduceIte, hk]
            exact p₀.adj_getVert_succ (by omega)
          · by_cases hkd : k = d
            · have hnot : ¬ d + 1 ≤ d := by omega
              simp only [hkd, le_rfl, ↓reduceIte, hnot, hp₀_end, Nat.add_sub_cancel_left,
                Nat.cast_one, mul_one]
              rw [← tree3.dist_eq_one_iff_adj, hx]
              rcases hs with rfl | rfl <;> omega
            · have hk1 : ¬ k ≤ d := by omega
              simp only [hk1, ↓reduceIte, hk]
              rw [← tree3.dist_eq_one_iff_adj, hx]
              have hsub : k + 1 - d = (k - d) + 1 := by omega
              rw [hsub]
              rcases hs with rfl | rfl <;> omega
        injective := fun a b hab ↦ by
          have hlen_prefix : ∀ j ≤ d, tree3.dist root3 (p₀.getVert j) ≤ j := by
            intro j hj
            induction j with
            | zero =>
              rw [p₀.getVert_zero, SimpleGraph.dist_self]
            | succ j ih =>
              have htri : tree3.dist root3 (p₀.getVert (j + 1)) ≤
                  tree3.dist root3 (p₀.getVert j) +
                    tree3.dist (p₀.getVert j) (p₀.getVert (j + 1)) :=
                isTree_tree3.connected.dist_triangle
              have hadj1 : tree3.dist (p₀.getVert j) (p₀.getVert (j + 1)) = 1 :=
                tree3.dist_eq_one_iff_adj.mpr (p₀.adj_getVert_succ (by omega))
              have ih' := ih (by omega)
              omega
          have hlen_suffix : ∀ m ≤ d, tree3.dist (p₀.getVert (d - m)) (x n₀) ≤ m := by
            intro m hm
            induction m with
            | zero =>
              rw [Nat.sub_zero, hp₀_end, SimpleGraph.dist_self]
            | succ m ih =>
              have htri : tree3.dist (p₀.getVert (d - (m + 1))) (x n₀) ≤
                  tree3.dist (p₀.getVert (d - (m + 1))) (p₀.getVert (d - m)) +
                    tree3.dist (p₀.getVert (d - m)) (x n₀) :=
                isTree_tree3.connected.dist_triangle
              have hstep_idx : d - (m + 1) + 1 = d - m := by omega
              have hadj1 : tree3.dist (p₀.getVert (d - (m + 1))) (p₀.getVert (d - m)) = 1 := by
                rw [← hstep_idx]
                exact tree3.dist_eq_one_iff_adj.mpr (p₀.adj_getVert_succ (by omega))
              have ih' := ih (by omega)
              omega
          have hlen_f : ∀ k : ℕ, tree3.dist root3
              (if k ≤ d then p₀.getVert k else x (n₀ + s * ((k - d : ℕ) : ℤ))) = k := by
            intro k
            by_cases hk : k ≤ d
            · simp only [hk, ↓reduceIte]
              have hmem := p₀.getVert_mem_support k
              have hsum := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem
              have hle1 := hlen_prefix k hk
              have hle2 : tree3.dist (p₀.getVert k) (x n₀) ≤ d - k := by
                simpa [Nat.sub_sub_self hk] using hlen_suffix (d - k) (Nat.sub_le d k)
              omega
            · simp only [hk, ↓reduceIte, hside_dist s hs]
              omega
          have := congrArg (tree3.dist root3) hab
          rwa [hlen_f a, hlen_f b] at this }
    let ξ := mkRay 1 (Or.inl rfl)
    let η := mkRay (-1) (Or.inr rfl)
    have hne : ξ ≠ η := by
      intro heq
      have h1 := congrArg (fun ζ : Boundary3 ↦ ζ (d + 1)) heq
      have hnot : ¬ d + 1 ≤ d := by omega
      simp only [ξ, η, mkRay, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_one,
        mul_one] at h1
      have hdist0 : tree3.dist (x (n₀ + 1)) (x (n₀ + -1)) = 0 := by
        rw [h1, SimpleGraph.dist_self]
      rw [hx] at hdist0
      omega
    have hdepth : rayMeetDepth ξ η = d := by
      refine le_antisymm (Nat.sInf_le ?_) ?_
      · have hnot : ¬ d + 1 ≤ d := by omega
        simp only [Set.mem_ofPred_eq, ξ, η, mkRay, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
          Nat.cast_one, neg_mul, one_mul]
        intro h1
        have hdist0 : tree3.dist (x (n₀ + 1)) (x (n₀ + -1)) = 0 := by
          rw [h1, SimpleGraph.dist_self]
        rw [hx] at hdist0
        omega
      · rw [le_rayMeetDepth_iff hne d]
        simp [ξ, η, mkRay]
    refine ⟨lineOfRays ⟨(ξ, η), hne⟩, ?_⟩
    ext v
    simp only [mem_lineVerts_lineOfRays_iff, hdepth, Set.mem_range]
    constructor
    · rintro ⟨k, hk, rfl | rfl⟩
      · by_cases hkd : k = d
        · refine ⟨n₀, ?_⟩
          simp only [ξ, mkRay, hkd, le_rfl, ↓reduceIte]
          exact hp₀_end.symm
        · have hnot : ¬ k ≤ d := by omega
          exact ⟨n₀ + 1 * ((k - d : ℕ) : ℤ), by simp [ξ, mkRay, hnot]⟩
      · by_cases hkd : k = d
        · refine ⟨n₀, ?_⟩
          simp only [η, mkRay, hkd, le_rfl, ↓reduceIte]
          exact hp₀_end.symm
        · have hnot : ¬ k ≤ d := by omega
          exact ⟨n₀ + (-1) * ((k - d : ℕ) : ℤ), by simp [η, mkRay, hnot]⟩
    · rintro ⟨n, rfl⟩
      rcases le_or_gt n₀ n with hn | hn
      · refine ⟨d + (n - n₀).natAbs, Nat.le_add_right d _, Or.inl ?_⟩
        by_cases h0 : (n - n₀).natAbs = 0
        · have hnn₀ : n = n₀ := by omega
          rw [hnn₀]
          simp only [ξ, mkRay, sub_self, Int.natAbs_zero, add_zero, le_rfl, ↓reduceIte]
          exact hp₀_end.symm
        · have hnot : ¬ d + (n - n₀).natAbs ≤ d := by omega
          simp only [ξ, mkRay, hnot, ↓reduceIte, Nat.add_sub_cancel_left, one_mul]
          congr 1
          omega
      · refine ⟨d + (n₀ - n).natAbs, Nat.le_add_right d _, Or.inr ?_⟩
        have hnot : ¬ d + (n₀ - n).natAbs ≤ d := by omega
        simp only [η, mkRay, hnot, ↓reduceIte, Nat.add_sub_cancel_left, neg_mul, one_mul]
        congr 1
        omega
  obtain ⟨ℓ, hℓ⟩ := hbuild
  exact ⟨ℓ, hℓ, fun ℓ' hℓ' ↦ line_ext_of_lineVerts (hℓ'.trans hℓ.symm)⟩

/-- The unique line traced by a bi-infinite geodesic $(x_n)_{n \in \mathbb{Z}}$. -/
noncomputable def lineOfBiInfiniteGeodesic {x : ℤ → Tree3} (hx : IsBiInfiniteGeodesic x) : Line3 :=
  Classical.choose (existsUnique_line_of_isBiInfiniteGeodesic hx).exists

@[simp]
theorem lineVerts_lineOfBiInfiniteGeodesic {x : ℤ → Tree3} (hx : IsBiInfiniteGeodesic x) :
    lineVerts (lineOfBiInfiniteGeodesic hx) = Set.range x :=
  Classical.choose_spec (existsUnique_line_of_isBiInfiniteGeodesic hx).exists

end LineGeometry

/-! ### 3. Hitting Sets and Claim 1 (`\label{claimpisystem}`) -/

section HittingSetsAndPiSystem

/-- The set $\langle S \rangle$ of lines in $\mathbb{L}$ that hit a subset
$S \subseteq \mathbb{T}$. -/
noncomputable def lineHitsSet (S : Set Tree3) : Set Line3 :=
  {ℓ : Line3 | (lineVerts ℓ ∩ S).Nonempty}

/-- The set $\langle x \rangle$ of lines in $\mathbb{L}$ passing through a vertex
$x \in \mathbb{T}$. -/
noncomputable def linePasses (x : Tree3) : Set Line3 :=
  {ℓ : Line3 | x ∈ lineVerts ℓ}

/-- The set $\langle x, y \rangle = \langle x \rangle \cap \langle y \rangle$ of lines in
$\mathbb{L}$ passing through both $x$ and $y$. -/
noncomputable def linePassesBoth (x y : Tree3) : Set Line3 :=
  linePasses x ∩ linePasses y

@[simp]
theorem lineHitsSet_singleton (x : Tree3) : lineHitsSet {x} = linePasses x := by
  ext ℓ
  simp [lineHitsSet, linePasses]

@[simp]
theorem mem_linePasses_iff {ℓ : Line3} {x : Tree3} : ℓ ∈ linePasses x ↔ x ∈ lineVerts ℓ :=
  Iff.rfl

@[simp]
theorem mem_linePassesBoth_iff {ℓ : Line3} {x y : Tree3} :
    ℓ ∈ linePassesBoth x y ↔ x ∈ lineVerts ℓ ∧ y ∈ lineVerts ℓ :=
  Iff.rfl

theorem linePassesBoth_comm (x y : Tree3) : linePassesBoth x y = linePassesBoth y x :=
  Set.inter_comm _ _

/-- The collection
$\mathcal{C} = \{\langle x, y \rangle : x \neq y \in \mathbb{T}\} \cup \{\emptyset\}$
of Claim 1 (`\label{claimpisystem}`). -/
noncomputable def lineCylinderSystem : Set (Set Line3) :=
  {S : Set Line3 | (∃ x y : Tree3, x ≠ y ∧ S = linePassesBoth x y) ∨ S = ∅}

/-- **Claim 1 (`\label{claimpisystem}`, part 1)**: $\mathcal{C}$ is a $\pi$-system. -/
theorem isPiSystem_lineCylinderSystem : IsPiSystem lineCylinderSystem := by
  rintro S₁ hS₁ S₂ hS₂ hne
  rcases hS₁ with ⟨x₁, y₁, hxy₁, rfl⟩ | rfl
  · rcases hS₂ with ⟨x₂, y₂, hxy₂, rfl⟩ | rfl
    · obtain ⟨ℓ₀, hℓ₀₁, hℓ₀₂⟩ := hne
      obtain ⟨z, hz_geo, hrange⟩ := exists_biInfiniteGeodesic_lineVerts ℓ₀
      have hx₁ : x₁ ∈ Set.range z := hrange ▸ hℓ₀₁.1
      have hy₁ : y₁ ∈ Set.range z := hrange ▸ hℓ₀₁.2
      have hx₂ : x₂ ∈ Set.range z := hrange ▸ hℓ₀₂.1
      have hy₂ : y₂ ∈ Set.range z := hrange ▸ hℓ₀₂.2
      obtain ⟨a, rfl⟩ := hx₁
      obtain ⟨b, rfl⟩ := hy₁
      obtain ⟨c, rfl⟩ := hx₂
      obtain ⟨d, rfl⟩ := hy₂
      have hab : a ≠ b := fun h ↦ hxy₁ (congrArg z h)
      let m := min (min a b) (min c d)
      let M := max (max a b) (max c d)
      have hmM : m < M := by omega
      have huv_ne : z m ≠ z M := by
        intro heq
        have hdist0 : tree3.dist (z m) (z M) = 0 := by rw [heq, SimpleGraph.dist_self]
        rw [hz_geo] at hdist0
        omega
      refine Or.inl ⟨z m, z M, huv_ne, ?_⟩
      ext ℓ
      simp only [Set.mem_inter_iff, mem_linePassesBoth_iff]
      refine ⟨fun ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ ↦ ⟨?_, ?_⟩, fun ⟨hm_mem, hM_mem⟩ ↦ ?_⟩
      · by_cases h1 : m = a ∨ m = b
        · rcases h1 with h | h
          · rwa [h]
          · rwa [h]
        · have h2 : m = c ∨ m = d := by omega
          rcases h2 with h | h
          · rwa [h]
          · rwa [h]
      · by_cases h1 : M = a ∨ M = b
        · rcases h1 with h | h
          · rwa [h]
          · rwa [h]
        · have h2 : M = c ∨ M = d := by omega
          rcases h2 with h | h
          · rwa [h]
          · rwa [h]
      · have hseg (r : ℤ) (hr1 : m ≤ r) (hr2 : r ≤ M) : z r ∈ lineVerts ℓ := by
          have hmem_walk : z r ∈ (isTree_tree3.uniquePath (z m) (z M)).support := by
            rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq,
              hz_geo, hz_geo, hz_geo]
            omega
          exact mem_lineVerts_of_mem_uniquePath hm_mem hM_mem hmem_walk
        exact ⟨⟨hseg a (by omega) (by omega), hseg b (by omega) (by omega)⟩,
          ⟨hseg c (by omega) (by omega), hseg d (by omega) (by omega)⟩⟩
    · simp at hne
  · simp at hne

/-- For non-descendant vertices $x, y \in \mathbb{T}$, `lineOfRays ⁻¹' (linePassesBoth x y)` is
the union of `sector x ×ˢ sector y` and `sector y ×ˢ sector x` in `OffDiagBoundary3`. -/
theorem preimage_linePassesBoth_nonDescendant {x y : Tree3}
    (hxy : ¬ isTree_tree3.IsAncestor root3 x y)
    (hyx : ¬ isTree_tree3.IsAncestor root3 y x) :
    lineOfRays ⁻¹' (linePassesBoth x y) =
      {p : OffDiagBoundary3 |
        (RayPasses p.1.1 x ∧ RayPasses p.1.2 y) ∨
          (RayPasses p.1.1 y ∧ RayPasses p.1.2 x)} := by
  ext p
  simp only [Set.mem_preimage, mem_linePassesBoth_iff,
    mem_lineVerts_lineOfRays_iff_rayPasses, Set.mem_ofPred_eq]
  have htri1 : tree3.dist root3 y ≤ tree3.dist root3 x + tree3.dist x y :=
    isTree_tree3.connected.dist_triangle
  have htri2 : tree3.dist root3 x ≤ tree3.dist root3 y + tree3.dist x y := by
    rw [SimpleGraph.dist_comm (G := tree3) (u := x) (v := y)]
    exact isTree_tree3.connected.dist_triangle
  constructor
  · rintro ⟨⟨hx1 | hx2, hdx⟩, ⟨hy1 | hy2, hdy⟩⟩
    · exfalso
      have h1 := (rayPasses_iff p.1.1 x).mp hx1
      have h2 := (rayPasses_iff p.1.1 y).mp hy1
      rcases le_or_gt (tree3.dist root3 x) (tree3.dist root3 y) with hle | hlt
      · apply hxy
        rw [← h1, ← h2]
        exact p.1.1.isAncestor_apply_of_le hle
      · apply hyx
        rw [← h1, ← h2]
        exact p.1.1.isAncestor_apply_of_le hlt.le
    · exact Or.inl ⟨hx1, hy2⟩
    · exact Or.inr ⟨hy1, hx2⟩
    · exfalso
      have h1 := (rayPasses_iff p.1.2 x).mp hx2
      have h2 := (rayPasses_iff p.1.2 y).mp hy2
      rcases le_or_gt (tree3.dist root3 x) (tree3.dist root3 y) with hle | hlt
      · apply hxy
        rw [← h1, ← h2]
        exact p.1.2.isAncestor_apply_of_le hle
      · apply hyx
        rw [← h1, ← h2]
        exact p.1.2.isAncestor_apply_of_le hlt.le
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · obtain ⟨_, hdepth⟩ := rayMeetDepth_nonDescendant hxy hyx hx hy
      exact ⟨⟨Or.inl hx, by omega⟩, ⟨Or.inr hy, by omega⟩⟩
    · obtain ⟨_, hdepth⟩ := rayMeetDepth_nonDescendant hyx hxy hy hx
      rw [SimpleGraph.dist_comm (G := tree3) (u := y) (v := x)] at hdepth
      exact ⟨⟨Or.inr hx, by omega⟩, ⟨Or.inl hy, by omega⟩⟩

/-- When $x \prec y$ ($x$ is a strict ancestor of $y$), `lineOfRays ⁻¹' (linePassesBoth x y)`
consists of ray pairs where one ray passes through $y$ and the two rays diverge at depth
$\le |x|$. -/
theorem preimage_linePassesBoth_of_isAncestor {x y : Tree3}
    (hxy : isTree_tree3.IsAncestor root3 x y) (hne : x ≠ y) :
    lineOfRays ⁻¹' (linePassesBoth x y) =
      {p : OffDiagBoundary3 |
        (RayPasses p.1.1 y ∨ RayPasses p.1.2 y) ∧
          rayMeetDepth p.1.1 p.1.2 ≤ tree3.dist root3 x} := by
  ext p
  simp only [Set.mem_preimage, mem_linePassesBoth_iff,
    mem_lineVerts_lineOfRays_iff_rayPasses, Set.mem_ofPred_eq]
  have hlt : tree3.dist root3 x < tree3.dist root3 y := by
    rw [← vertexLength_root3, ← vertexLength_root3]
    exact isTree_tree3.vertexLength_lt_of_isAncestor_ne hxy hne
  refine ⟨fun ⟨⟨_, hdx⟩, ⟨hy, _⟩⟩ ↦ ⟨hy, hdx⟩, fun ⟨hy, hdx⟩ ↦ ⟨⟨?_, hdx⟩, ⟨hy, by omega⟩⟩⟩
  rcases hy with hy1 | hy2
  · exact Or.inl (hy1.of_isAncestor hxy)
  · exact Or.inr (hy2.of_isAncestor hxy)

/-- Every hitting-pair cylinder `linePassesBoth x y` ($x \neq y$) is clopen in `Line3`. -/
theorem isClopen_linePassesBoth {x y : Tree3} (hxy : x ≠ y) :
    IsClopen (linePassesBoth x y) := by
  have hclopen_pre : IsClopen (lineOfRays ⁻¹' (linePassesBoth x y)) := by
    have hsec_clopen (u : Tree3) : IsClopen {p : OffDiagBoundary3 | RayPasses p.1.1 u} :=
      (isTree_tree3.isClopen_boundarySector root3 u).preimage
        (continuous_fst.comp continuous_subtype_val)
    have hsec_clopen2 (u : Tree3) : IsClopen {p : OffDiagBoundary3 | RayPasses p.1.2 u} :=
      (isTree_tree3.isClopen_boundarySector root3 u).preimage
        (continuous_snd.comp continuous_subtype_val)
    have hdepth_clopen (z : Tree3) :
        IsClopen {p : OffDiagBoundary3 | rayMeetDepth p.1.1 p.1.2 ≤ tree3.dist root3 z} := by
      have heq : {p : OffDiagBoundary3 | rayMeetDepth p.1.1 p.1.2 ≤ tree3.dist root3 z} =
          {p : OffDiagBoundary3 |
            p.1.1 (tree3.dist root3 z + 1) ≠ p.1.2 (tree3.dist root3 z + 1)} := by
        ext p
        simp only [Set.mem_ofPred_eq, ne_eq]
        rw [← not_iff_not, not_le, not_not]
        exact Nat.lt_iff_add_one_le.trans (le_rayMeetDepth_iff p.2 (tree3.dist root3 z + 1))
      rw [heq]
      let _ : TopologicalSpace Tree3 := ⊥
      have _ : DiscreteTopology Tree3 := ⟨rfl⟩
      have hc1 : Continuous (fun p : OffDiagBoundary3 ↦ p.1.1 (tree3.dist root3 z + 1)) :=
        (continuous_apply _).comp
          (continuous_induced_dom.comp (continuous_fst.comp continuous_subtype_val))
      have hc2 : Continuous (fun p : OffDiagBoundary3 ↦ p.1.2 (tree3.dist root3 z + 1)) :=
        (continuous_apply _).comp
          (continuous_induced_dom.comp (continuous_snd.comp continuous_subtype_val))
      exact (isClopen_discrete {q : Tree3 × Tree3 | q.1 ≠ q.2}).preimage (hc1.prodMk hc2)
    by_cases hanc1 : isTree_tree3.IsAncestor root3 x y
    · rw [preimage_linePassesBoth_of_isAncestor hanc1 hxy]
      exact ((hsec_clopen y).union (hsec_clopen2 y)).inter (hdepth_clopen x)
    by_cases hanc2 : isTree_tree3.IsAncestor root3 y x
    · rw [linePassesBoth_comm, preimage_linePassesBoth_of_isAncestor hanc2 hxy.symm]
      exact ((hsec_clopen x).union (hsec_clopen2 x)).inter (hdepth_clopen y)
    · rw [preimage_linePassesBoth_nonDescendant hanc1 hanc2]
      exact ((hsec_clopen x).inter (hsec_clopen2 y)).union
        ((hsec_clopen y).inter (hsec_clopen2 x))
  exact ⟨isClosed_line3_iff.mpr hclopen_pre.isClosed, isOpen_line3_iff.mpr hclopen_pre.isOpen⟩

private lemma isOpen_eq_iUnion_linePassesBoth {U : Set Line3} (hU : IsOpen U) :
    U = ⋃ (q : {q : Tree3 × Tree3 // q.1 ≠ q.2 ∧ linePassesBoth q.1 q.2 ⊆ U}),
      linePassesBoth q.1.1 q.1.2 := by
  ext ℓ
  simp only [Set.mem_iUnion]
  refine ⟨fun hℓU ↦ ?_, fun ⟨q, hℓq⟩ ↦ q.2.2 hℓq⟩
  obtain ⟨p, rfl⟩ := surjective_lineOfRays ℓ
  have hopen_pre : IsOpen (lineOfRays ⁻¹' U) := isOpen_line3_iff.mp hU
  rw [isOpen_induced_iff] at hopen_pre
  obtain ⟨V, hV_open, hV_eq⟩ := hopen_pre
  have hpV : p.1 ∈ V := by
    rw [← Set.mem_preimage, hV_eq]
    exact hℓU
  rw [isOpen_prod_iff] at hV_open
  obtain ⟨V₁, V₂, hV₁, hV₂, hp₁, hp₂, hV₁₂⟩ := hV_open p.1.1 p.1.2 hpV
  have hbasis := isTree_tree3.isTopologicalBasis_boundarySector root3
  obtain ⟨_, ⟨u₀, rfl⟩, hp₁_u₀, hu₀_V₁⟩ := hbasis.exists_subset_of_mem_open hp₁ hV₁
  obtain ⟨_, ⟨v₀, rfl⟩, hp₂_v₀, hv₀_V₂⟩ := hbasis.exists_subset_of_mem_open hp₂ hV₂
  set d := rayMeetDepth p.1.1 p.1.2
  set m₁ := max (tree3.dist root3 u₀) (d + 1)
  set m₂ := max (tree3.dist root3 v₀) (d + 1)
  let u := p.1.1 m₁
  let v := p.1.2 m₂
  have hu_sector : isTree_tree3.boundarySector root3 u ⊆
      isTree_tree3.boundarySector root3 u₀ := by
    refine isTree_tree3.boundarySector_subset_of_isAncestor ?_
    have hu₀_eq : u₀ = p.1.1 (tree3.dist root3 u₀) :=
      ((rayPasses_iff p.1.1 u₀).mp hp₁_u₀).symm
    rw [hu₀_eq]
    exact p.1.1.isAncestor_apply_of_le (le_max_left _ _)
  have hv_sector : isTree_tree3.boundarySector root3 v ⊆
      isTree_tree3.boundarySector root3 v₀ := by
    refine isTree_tree3.boundarySector_subset_of_isAncestor ?_
    have hv₀_eq : v₀ = p.1.2 (tree3.dist root3 v₀) :=
      ((rayPasses_iff p.1.2 v₀).mp hp₂_v₀).symm
    rw [hv₀_eq]
    exact p.1.2.isAncestor_apply_of_le (le_max_left _ _)
  have hnot1 : ¬ isTree_tree3.IsAncestor root3 u v := by
    intro hanc
    have hstep := p.1.2.eq_of_isAncestor_apply hanc
    dsimp only [u] at hstep
    rw [p.1.1.vertexLength_apply] at hstep
    exact rayMeetDepth_spec p.2 (p.1.1.eq_of_apply_eq p.1.2 (le_max_right _ _) hstep)
  have hnot2 : ¬ isTree_tree3.IsAncestor root3 v u := by
    intro hanc
    have hstep := p.1.1.eq_of_isAncestor_apply hanc
    dsimp only [v] at hstep
    rw [p.1.2.vertexLength_apply] at hstep
    exact rayMeetDepth_spec p.2 (p.1.1.eq_of_apply_eq p.1.2 (le_max_right _ _) hstep.symm)
  have huv_ne : u ≠ v := fun h ↦ hnot1 (h ▸ isTree_tree3.isAncestor_refl root3 v)
  have hsub_U : linePassesBoth u v ⊆ U := by
    intro ℓ' hℓ'
    obtain ⟨q, rfl⟩ := surjective_lineOfRays ℓ'
    have hpre := preimage_linePassesBoth_nonDescendant hnot1 hnot2
    have hq_mem : q ∈ lineOfRays ⁻¹' (linePassesBoth u v) := hℓ'
    rw [hpre] at hq_mem
    rcases hq_mem with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · have hqV : q.1 ∈ V := hV₁₂ ⟨hu₀_V₁ (hu_sector hq1), hv₀_V₂ (hv_sector hq2)⟩
      have hq_pre : q ∈ Subtype.val ⁻¹' V := hqV
      rw [hV_eq] at hq_pre
      exact hq_pre
    · have hswapV : (swapRays q).1 ∈ V := hV₁₂ ⟨hu₀_V₁ (hu_sector hq2), hv₀_V₂ (hv_sector hq1)⟩
      have hswap_pre : swapRays q ∈ Subtype.val ⁻¹' V := hswapV
      rw [hV_eq] at hswap_pre
      rw [← lineOfRays_swapRays q]
      exact hswap_pre
  refine ⟨⟨(u, v), huv_ne, hsub_U⟩, ?_⟩
  simp only [mem_linePassesBoth_iff, mem_lineVerts_lineOfRays_iff]
  refine ⟨⟨m₁, by omega, Or.inl rfl⟩, ⟨m₂, by omega, Or.inr rfl⟩⟩

/-- **Claim 1 (`\label{claimpisystem}`, part 2)**: The $\pi$-system $\mathcal{C}$ generates the
Borel $\sigma$-algebra on $\mathbb{L}$. -/
theorem borel_eq_generateFrom_lineCylinderSystem :
    borel Line3 = MeasurableSpace.generateFrom lineCylinderSystem := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    rw [isOpen_eq_iUnion_linePassesBoth hU]
    have _ : Countable Tree3 := SimpleGraph.instCountableRegularTreeVertex 3
    refine MeasurableSet.iUnion fun q ↦ MeasurableSpace.measurableSet_generateFrom ?_
    exact Or.inl ⟨q.1.1, q.1.2, q.2.1, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S (⟨x, y, hxy, rfl⟩ | rfl)
    · exact MeasurableSpace.measurableSet_generateFrom (isClopen_linePassesBoth hxy).isOpen
    · exact MeasurableSet.empty

end HittingSetsAndPiSystem

/-! ### 4. Action of Graph Automorphisms on $\mathbb{L}$ -/

section AutomorphismAction

/-- Pushing a bi-infinite geodesic forward along a graph automorphism `φ : tree3 ≃g tree3` yields
a bi-infinite geodesic. -/
theorem isBiInfiniteGeodesic_map (φ : tree3 ≃g tree3) {x : ℤ → Tree3}
    (hx : IsBiInfiniteGeodesic x) : IsBiInfiniteGeodesic (φ ∘ x) := fun m n ↦ by
  simp only [Function.comp_apply, φ.dist_eq, hx m n]

/-- Action of a graph automorphism `φ : tree3 ≃g tree3` on `Line3`, sending `{x_n}` to
`{φ(x_n)}`. -/
noncomputable def autLineFun (φ : tree3 ≃g tree3) (ℓ : Line3) : Line3 :=
  lineOfBiInfiniteGeodesic
    (isBiInfiniteGeodesic_map φ (exists_biInfiniteGeodesic_lineVerts ℓ).choose_spec.1)

/-- The image of a line under `autLineFun φ` has vertex set `φ '' lineVerts ℓ`. -/
@[simp]
theorem lineVerts_autLineFun (φ : tree3 ≃g tree3) (ℓ : Line3) :
    lineVerts (autLineFun φ ℓ) = φ '' lineVerts ℓ := by
  set x := (exists_biInfiniteGeodesic_lineVerts ℓ).choose
  have hx := (exists_biInfiniteGeodesic_lineVerts ℓ).choose_spec.2
  rw [autLineFun, lineVerts_lineOfBiInfiniteGeodesic, Set.range_comp, ← hx]

@[simp]
theorem autLineFun_symm_apply (φ : tree3 ≃g tree3) (ℓ : Line3) :
    autLineFun φ.symm (autLineFun φ ℓ) = ℓ := by
  refine line_ext_of_lineVerts ?_
  rw [lineVerts_autLineFun, lineVerts_autLineFun, ← Set.image_comp]
  ext y
  simp only [Set.mem_image, Function.comp_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, φ.symm_apply_apply]; exact hx,
    fun hy ↦ ⟨y, hy, φ.symm_apply_apply y⟩⟩

@[simp]
theorem autLineFun_apply_symm (φ : tree3 ≃g tree3) (ℓ : Line3) :
    autLineFun φ (autLineFun φ.symm ℓ) = ℓ := by
  refine line_ext_of_lineVerts ?_
  rw [lineVerts_autLineFun, lineVerts_autLineFun, ← Set.image_comp]
  ext y
  simp only [Set.mem_image, Function.comp_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, φ.apply_symm_apply]; exact hx,
    fun hy ↦ ⟨y, hy, φ.apply_symm_apply y⟩⟩

/-- Preimage of a hitting-pair cylinder $\langle x, y \rangle$ under `autLineFun φ` is
$\langle \phi^{-1}(x), \phi^{-1}(y) \rangle$. -/
@[simp]
theorem autLineFun_preimage_linePassesBoth (φ : tree3 ≃g tree3) (x y : Tree3) :
    autLineFun φ ⁻¹' (linePassesBoth x y) = linePassesBoth (φ.symm x) (φ.symm y) := by
  ext ℓ
  simp only [Set.mem_preimage, mem_linePassesBoth_iff, lineVerts_autLineFun, Set.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact ⟨by rw [φ.symm_apply_apply]; exact hu, by rw [φ.symm_apply_apply]; exact hv⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨φ.symm x, hx, φ.apply_symm_apply x⟩, ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩

/-- `autLineFun φ` is continuous in the final topology on `Line3`. -/
theorem continuous_autLineFun (φ : tree3 ≃g tree3) : Continuous (autLineFun φ) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_eq_iUnion_linePassesBoth hU, Set.preimage_iUnion]
  refine isOpen_iUnion fun q ↦ ?_
  rw [autLineFun_preimage_linePassesBoth]
  exact (isClopen_linePassesBoth (φ.symm.injective.ne q.2.1)).isOpen

/-- The homeomorphism `Line3 ≃ₜ Line3` induced by a graph automorphism `φ : tree3 ≃g tree3`. -/
noncomputable def autLine (φ : tree3 ≃g tree3) : Line3 ≃ₜ Line3 where
  toFun := autLineFun φ
  invFun := autLineFun φ.symm
  left_inv := autLineFun_symm_apply φ
  right_inv := autLineFun_apply_symm φ
  continuous_toFun := continuous_autLineFun φ
  continuous_invFun := continuous_autLineFun φ.symm

@[simp]
theorem autLine_lineVerts (φ : tree3 ≃g tree3) (ℓ : Line3) :
    lineVerts (autLine φ ℓ) = φ '' lineVerts ℓ :=
  lineVerts_autLineFun φ ℓ

@[simp]
theorem autLine_preimage_linePassesBoth (φ : tree3 ≃g tree3) (x y : Tree3) :
    autLine φ ⁻¹' (linePassesBoth x y) = linePassesBoth (φ.symm x) (φ.symm y) :=
  autLineFun_preimage_linePassesBoth φ x y

/-- `autLine φ` is Borel measurable. -/
theorem measurable_autLine (φ : tree3 ≃g tree3) : Measurable (autLine φ) :=
  (autLine φ).continuous.measurable

end AutomorphismAction

end Papers.arxiv_2310_09286
