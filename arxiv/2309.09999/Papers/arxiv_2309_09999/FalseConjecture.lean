module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.KempeOrbitsAndExtensions

/-!
# Type A Is Just a Syndrome: Disproof of Conjecture `thm:4bsufnes` (`sec:falseconjecture`)

Formalizes Section 13 (*"Type A is just a syndrome"*, `RGB2_nolineno.tex:825-859`) of
`arXiv:2309.09999v1`:

1. **`\mathcal{BT}_{4b}` and the Type A Syndrome (`IsBT4b`, `HasTypeASyndrome`)**: defines all-blue
   outer-boundary `R`-tilings without odd cycles on `Q = M - {e}` and the dual even-length
   red/green Kempe-chain property across `a = d₀.fst` and `b = d₀.snd`, proving that every extremum
   non-`4`-colorable MPG satisfies `HasTypeASyndrome` along every edge (`hasTypeASyndrome_of_ep`).
2. **Author's False Conjecture `thm:4bsufnes` (`TypeASyndromeConjecture`)**: states the sufficiency
   characterization conjectured and disproved in `RGB2_nolineno.tex:829-831`.
3. **Explicit `6`-Vertex Counterexample `M₁` (`M1Graph`, `m1PlanarMap`)**: constructs the `6`-vertex
   maximal planar graph `M₁` (`12` edges, `8` triangular faces, non-edges `{2, 3}`, `{3, 4}`,
   `{2, 5}`), proves `isMPG_m1PlanarMap` and `colorable_four_m1Graph`, shows
   `|\mathcal{BT}_{4b}(M₁ - {e})| = 1` (`m1_bt4b_eq_singleton`) and `hasTypeASyndrome_m1PlanarMap`,
   and disproves `TypeASyndromeConjecture ω` for all `ω ≥ 6` (`not_typeASyndromeConjecture`,
   `not_typeASyndromeConjecture_of_ep`).
4. **Explicit `8`-Vertex Counterexample `M₂` (`M2Graph`, `m2PlanarMap`, Figure 33)**: constructs the
   `8`-vertex maximal planar graph `M₂` (`18` edges, `12` triangular faces, from
   `EP_e_diamond_TypeA3.pdf` and `EP_e_diamond_TypeA4.pdf`), proves `isMPG_m2PlanarMap` and
   `colorable_four_m2Graph`, shows `|\mathcal{BT}_{4b}(M₂ - {e})| = 1` (`m2_bt4b_eq_singleton`)
   and `hasTypeASyndrome_m2PlanarMap`, giving the second counterexample of Example 13.2.
5. **Unconditional `1 : 2` Switching and `L165` Witnesses on `M₁`**: exhibits an explicit
   inhabited Type A tiling on `Q₁ = M₁ - {01}` that switches to two distinct Type B tilings
   (`m1_exists_two_distinct_typeB_switches`) and satisfies `#Type A ≠ #Type B`
   (`m1_ncard_typeA_ne_ncard_typeB`), plus a concrete unconditional witness on `M₁` for the
   `L165` index refutation (`m1_not_reachable_green_v2_v3_after_vcs_v2`).

## Main declarations

* `Papers.arxiv_2309_09999.IsBT4b`, `Papers.arxiv_2309_09999.HasTypeASyndrome`,
  `Papers.arxiv_2309_09999.hasTypeASyndrome_of_ep`
* `Papers.arxiv_2309_09999.TypeASyndromeConjecture`
* `Papers.arxiv_2309_09999.M1Graph`, `Papers.arxiv_2309_09999.m1PlanarMap`,
  `Papers.arxiv_2309_09999.isMPG_m1PlanarMap`, `Papers.arxiv_2309_09999.colorable_four_m1Graph`
* `Papers.arxiv_2309_09999.m1_bt4b_eq_singleton`,
  `Papers.arxiv_2309_09999.hasTypeASyndrome_m1PlanarMap`,
  `Papers.arxiv_2309_09999.not_typeASyndromeConjecture`,
  `Papers.arxiv_2309_09999.not_typeASyndromeConjecture_of_ep`
* `Papers.arxiv_2309_09999.M2Graph`, `Papers.arxiv_2309_09999.m2PlanarMap`,
  `Papers.arxiv_2309_09999.isMPG_m2PlanarMap`, `Papers.arxiv_2309_09999.colorable_four_m2Graph`,
  `Papers.arxiv_2309_09999.m2_bt4b_eq_singleton`,
  `Papers.arxiv_2309_09999.hasTypeASyndrome_m2PlanarMap`
* `Papers.arxiv_2309_09999.m1_exists_two_distinct_typeB_switches`,
  `Papers.arxiv_2309_09999.m1_ncard_typeA_ne_ncard_typeB`,
  `Papers.arxiv_2309_09999.m1_not_reachable_green_v2_v3_after_vcs_v2`

## Formalization notes

* Note on `RGB2_nolineno.tex:844`: the prose writes `$M_1, M_2 \in e\mathcal{MPGN}4$` in the first
  sentence of Example 13.2 before concluding two sentences later that `$M_1, M_2$ are 4-colorable
  if we color edge $e$ by red`; both `M1Graph` and `M2Graph` are indeed `4`-colorable MPGs
  (`colorable_four_m1Graph`, `colorable_four_m2Graph`), hence not in $e\mathcal{MPGN}4$.
* `m1_exists_two_distinct_typeB_switches` and `m1_ncard_typeA_ne_ncard_typeB` provide an
  unconditional concrete `6`-vertex `4`-semi-MPG witness for the `1 : 2` Type A-to-Type B switching
  law documented in `EDiamond.lean`, and `m1_not_reachable_green_v2_v3_after_vcs_v2` provides an
  unconditional concrete witness for the L165 typo refutation in `KempeOrbitsAndExtensions.lean`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. `\mathcal{BT}_{4b}`, Type A Syndrome, and False Conjecture `thm:4bsufnes` -/

section SyndromeDefs

variable {V : Type*}

/-- Membership in `\mathcal{BT}_{4b}(Q)` (`RGB2_nolineno.tex:603, 830`): an `R`-tiling without odd
cycles (`IsRTilingStar`) on a `4`-semi-MPG `(M_Q, d_out)` containing all four outer boundary edges
`0, 1, 2, 3`. -/
def IsBT4b {G : SimpleGraph V} (M_Q : PlanarMap G) (d_out : G.Dart) (T_b : Set (Sym2 V)) : Prop :=
  IsRTilingStar M_Q d_out T_b ∧
  outerEdge M_Q d_out 0 ∈ T_b ∧ outerEdge M_Q d_out 1 ∈ T_b ∧
  outerEdge M_Q d_out 2 ∈ T_b ∧ outerEdge M_Q d_out 3 ∈ T_b

theorem isBT4b_iff {G : SimpleGraph V} (M_Q : PlanarMap G) (d_out : G.Dart) (T_b : Set (Sym2 V)) :
    IsBT4b M_Q d_out T_b ↔
      IsRTilingStar M_Q d_out T_b ∧
      outerEdge M_Q d_out 0 ∈ T_b ∧ outerEdge M_Q d_out 1 ∈ T_b ∧
      outerEdge M_Q d_out 2 ∈ T_b ∧ outerEdge M_Q d_out 3 ∈ T_b := Iff.rfl

/-- The **Type A syndrome** along dart `d₀` of a finite MPG `M` (`RGB2_nolineno.tex:829-831`):
`\mathcal{BT}_{4b}(M - {e})` is nonempty, and for every `T_b ∈ \mathcal{BT}_{4b}(M - {e})` and
every `T_rgb` extending `T_b` as its `.blue` class, there exist both a simple `.red` path and a
simple `.green` path of even positive length (`≥ 2`) between `d₀.fst` and `d₀.snd` in `M - {e}`. -/
def HasTypeASyndrome [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) : Prop :=
  let Q := mpgDeleteEdge hM hcard4 d₀
  let d_out := deleteEdgeOuterDart hM d₀
  (∃ T_b, IsBT4b Q d_out T_b) ∧
  ∀ T_b : Set (Sym2 V), IsBT4b Q d_out T_b →
    ∀ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .blue = T_b →
      (∃ Pr : (T_rgb.colorGraph .red).Walk d₀.fst d₀.snd,
        Pr.IsPath ∧ Even Pr.length ∧ 2 ≤ Pr.length) ∧
      (∃ Pg : (T_rgb.colorGraph .green).Walk d₀.fst d₀.snd,
        Pg.IsPath ∧ Even Pg.length ∧ 2 ≤ Pg.length)

/-- **Necessary Direction of `thm:4bsufnes`**: every extremum non-`4`-colorable MPG `EP` satisfies
`HasTypeASyndrome` along every dart `d₀`. -/
theorem hasTypeASyndrome_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart) :
    HasTypeASyndrome hEP.isMPG (le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)) d₀ := by
  classical
  let Q := epDeleteEdge hEP d₀
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  let hsemi := isSemiMPG_epDeleteEdge hEP d₀
  refine ⟨?_, ?_⟩
  · obtain ⟨T₀, hT₀A⟩ := exists_typeA_of_ep hEP d₀
    obtain ⟨c₀, h0, h1, h2, h3⟩ := (RGBTiling.isTypeA_iff T₀).mp hT₀A
    let T₁ := T₀.permute (Equiv.swap c₀ .blue)
    refine ⟨T₁.colorSet .blue, hsemi.isRTilingStar_colorSet T₁ .blue, ?_, ?_, ?_, ?_⟩
    · exact (T₁.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q d_out 0,
        by rw [T₀.permute_color_of_mem _ (outerEdge_mem_edgeSet Q d_out 0), h0, swap_apply_left]⟩
    · exact (T₁.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q d_out 1,
        by rw [T₀.permute_color_of_mem _ (outerEdge_mem_edgeSet Q d_out 1), h1, swap_apply_left]⟩
    · exact (T₁.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q d_out 2,
        by rw [T₀.permute_color_of_mem _ (outerEdge_mem_edgeSet Q d_out 2), h2, swap_apply_left]⟩
    · exact (T₁.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q d_out 3,
        by rw [T₀.permute_color_of_mem _ (outerEdge_mem_edgeSet Q d_out 3), h3, swap_apply_left]⟩
  · rintro T_b ⟨_, h0, h1, h2, h3⟩ T_rgb rfl
    have hblue : T_rgb.color (outerEdge Q d_out 0) = .blue ∧
        T_rgb.color (outerEdge Q d_out 1) = .blue ∧
        T_rgb.color (outerEdge Q d_out 2) = .blue ∧
        T_rgb.color (outerEdge Q d_out 3) = .blue :=
      ⟨((T_rgb.mem_colorSet .blue _).mp h0).2, ((T_rgb.mem_colorSet .blue _).mp h1).2,
       ((T_rgb.mem_colorSet .blue _).mp h2).2, ((T_rgb.mem_colorSet .blue _).mp h3).2⟩
    obtain ⟨Pr, hPr_path, hPr_even, hPr_ge, _⟩ :=
      ep_ediamond_typeA_chains hEP d₀ T_rgb hblue (c := .red) (by decide)
    obtain ⟨Pg, hPg_path, hPg_even, hPg_ge, _⟩ :=
      ep_ediamond_typeA_chains hEP d₀ T_rgb hblue (c := .green) (by decide)
    exact ⟨⟨Pr, hPr_path, hPr_even, hPr_ge⟩, ⟨Pg, hPg_path, hPg_even, hPg_ge⟩⟩

/-- **Author's False Conjecture `thm:4bsufnes` (`RGB2_nolineno.tex:829-831`)**: asserts that among
finite MPGs `M` of order `≤ ω`, admitting an edge `d₀` with `HasTypeASyndrome` is necessary and
sufficient for `M ∈ e\mathcal{MPGN}4` (`IsExtremumNon4ColorableMPG M`). -/
def TypeASyndromeConjecture.{u} (ω : ℕ) : Prop :=
  ∀ (W : Type u) [Finite W] (G : SimpleGraph W) (M : PlanarMap G)
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card W),
    Nat.card W ≤ ω →
    ((∃ d₀ : G.Dart, HasTypeASyndrome hM hcard4 d₀) ↔ IsExtremumNon4ColorableMPG M)

end SyndromeDefs

/-! ### 2. Explicit `6`-Vertex Counterexample `M₁` (Figure 32, `RGB2_nolineno.tex:836-853`) -/

section CounterexampleM1

/-- The `6`-vertex maximal planar graph `M₁` of Figure 32 (`RGB2_nolineno.tex:836-845`,
`0 = a`, `1 = b`, `2 = N`, `3 = S`, `4 = u`, `5 = v`), missing only the three non-edges
`{2, 3}`, `{3, 4}`, `{2, 5}`. -/
def M1Graph : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ s(x, y) ≠ s(2, 3) ∧ s(x, y) ≠ s(3, 4) ∧ s(x, y) ≠ s(2, 5)
  symm := ⟨fun _ _ ⟨hne, h1, h2, h3⟩ ↦
    ⟨hne.symm, fun h ↦ h1 (Sym2.eq_swap.trans h),
     fun h ↦ h2 (Sym2.eq_swap.trans h), fun h ↦ h3 (Sym2.eq_swap.trans h)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelM1GraphAdj : DecidableRel M1Graph.Adj := fun x y ↦
  inferInstanceAs
    (Decidable (x ≠ y ∧ s(x, y) ≠ s(2, 3) ∧ s(x, y) ≠ s(3, 4) ∧ s(x, y) ≠ s(2, 5)))

private def m1RotFun (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 1 => 3 | 0, 3 => 5 | 0, 5 => 4 | 0, 4 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 2 => 4 | 1, 4 => 5 | 1, 5 => 3 | 1, 3 => 0
  | 2, 0 => 4 | 2, 4 => 1 | 2, 1 => 0
  | 3, 0 => 1 | 3, 1 => 5 | 3, 5 => 0
  | 4, 0 => 5 | 4, 5 => 1 | 4, 1 => 2 | 4, 2 => 0
  | 5, 0 => 3 | 5, 3 => 1 | 5, 1 => 4 | 5, 4 => 0
  | _, _ => v

private def m1RotInvFun (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 3 => 1 | 0, 5 => 3 | 0, 4 => 5 | 0, 2 => 4 | 0, 1 => 2
  | 1, 2 => 0 | 1, 4 => 2 | 1, 5 => 4 | 1, 3 => 5 | 1, 0 => 3
  | 2, 4 => 0 | 2, 1 => 4 | 2, 0 => 1
  | 3, 1 => 0 | 3, 5 => 1 | 3, 0 => 5
  | 4, 5 => 0 | 4, 1 => 5 | 4, 2 => 1 | 4, 0 => 2
  | 5, 3 => 0 | 5, 1 => 3 | 5, 4 => 1 | 5, 0 => 4
  | _, _ => v

private def m1FaceId (u v : Fin 6) : Fin 8 :=
  match u.val, v.val with
  | 0, 1 => 0 | 1, 2 => 0 | 2, 0 => 0
  | 1, 0 => 1 | 0, 3 => 1 | 3, 1 => 1
  | 0, 2 => 2 | 2, 4 => 2 | 4, 0 => 2
  | 2, 1 => 3 | 1, 4 => 3 | 4, 2 => 3
  | 0, 4 => 4 | 4, 5 => 4 | 5, 0 => 4
  | 4, 1 => 5 | 1, 5 => 5 | 5, 4 => 5
  | 0, 5 => 6 | 5, 3 => 6 | 3, 0 => 6
  | 5, 1 => 7 | 1, 3 => 7 | 3, 5 => 7
  | _, _ => 0

private def m1RotPerm : Perm M1Graph.Dart where
  toFun d := ⟨(d.fst, m1RotFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    revert h; fin_cases u <;> fin_cases v <;> decide⟩
  invFun d := ⟨(d.fst, m1RotInvFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    revert h; fin_cases u <;> fin_cases v <;> decide⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide

private lemma m1RotPerm_sameCycle (d₁ d₂ : M1Graph.Dart) (hfst : d₁.fst = d₂.fst) :
    m1RotPerm.SameCycle d₁ d₂ := by
  have h5 : ∀ a b : M1Graph.Dart, a.fst = b.fst →
      b = a ∨ b = m1RotPerm a ∨ b = (m1RotPerm ^ 2) a ∨
      b = (m1RotPerm ^ 3) a ∨ b = (m1RotPerm ^ 4) a := by decide
  rcases h5 d₁ d₂ hfst with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by rw [zpow_one]⟩
  · exact ⟨(2 : ℕ), by rw [zpow_natCast]⟩
  · exact ⟨(3 : ℕ), by rw [zpow_natCast]⟩
  · exact ⟨(4 : ℕ), by rw [zpow_natCast]⟩

/-- Combinatorial planar map structure on `M1Graph` with `8` triangular faces. -/
def m1PlanarMap : PlanarMap M1Graph where
  rot := m1RotPerm
  rot_fst _ := rfl
  sameCycle_of_fst_eq := m1RotPerm_sameCycle
  euler_eq_two := by
    have hcard : Fintype.card M1Graph.Dart = 24 := by decide
    have hD : Nat.card M1Graph.Dart = 24 := by rw [Nat.card_eq_fintype_card, hcard]
    have hE : TauCeti.orbitCount M1Graph.dartSymmPerm = 12 := by
      have hpm := (M1Graph.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
      rw [hD] at hpm; omega
    have hV : TauCeti.orbitCount m1RotPerm = 6 := by
      have hz : ∀ (m : ℤ) (d : M1Graph.Dart), ((m1RotPerm ^ m) d).fst = d.fst := fun m ↦
        Int.induction_on m (fun _ ↦ rfl)
          (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih]; rfl)
          (fun n ih d ↦ by
            rw [zpow_sub_one, Perm.mul_apply, ih]
            change (m1RotPerm⁻¹ d).fst = d.fst; rfl)
      let φV : Quotient (SameCycle.setoid m1RotPerm) → Fin 6 :=
        Quotient.lift (fun d : M1Graph.Dart ↦ d.fst) fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hz]
      have hinj : Function.Injective φV := fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        exact Quotient.sound (m1RotPerm_sameCycle a b h)
      have hsurj : Function.Surjective φV := fun u ↦ by
        fin_cases u
        · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(1, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(2, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(3, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(4, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(5, 0), by decide⟩, rfl⟩
      rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φV ⟨hinj, hsurj⟩), Nat.card_fin]
    have hF : TauCeti.orbitCount (M1Graph.dartSymmPerm * m1RotPerm) = 8 := by
      rw [TauCeti.orbitCount_mul_comm]
      let fp := m1RotPerm * M1Graph.dartSymmPerm
      have hid_step : ∀ d : M1Graph.Dart,
          m1FaceId (fp d).fst (fp d).snd = m1FaceId d.fst d.snd := by
        rintro ⟨⟨u, v⟩, h⟩; revert h; fin_cases u <;> fin_cases v <;> decide
      have hid_inv : ∀ d : M1Graph.Dart,
          m1FaceId (fp⁻¹ d).fst (fp⁻¹ d).snd = m1FaceId d.fst d.snd := fun d ↦ by
        have h := hid_step (fp⁻¹ d); simpa [fp] using h.symm
      have hid_zpow : ∀ (m : ℤ) (d : M1Graph.Dart),
          m1FaceId ((fp ^ m) d).fst ((fp ^ m) d).snd = m1FaceId d.fst d.snd := fun m ↦
        Int.induction_on m (fun _ ↦ rfl)
          (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hid_step])
          (fun n ih d ↦ by rw [zpow_sub_one, Perm.mul_apply, ih, hid_inv])
      let φF : Quotient (SameCycle.setoid fp) → Fin 8 :=
        Quotient.lift (fun d : M1Graph.Dart ↦ m1FaceId d.fst d.snd)
          fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hid_zpow]
      have hcyc3 : ∀ a b : M1Graph.Dart, m1FaceId a.fst a.snd = m1FaceId b.fst b.snd →
          b = a ∨ b = fp a ∨ b = (fp ^ 2) a := by decide
      have hinj : Function.Injective φF := fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        apply Quotient.sound
        rcases hcyc3 a b h with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by rw [zpow_one]⟩
        · exact ⟨(2 : ℕ), by rw [zpow_natCast]⟩
      have hsurj : Function.Surjective φF := fun f ↦ by
        fin_cases f
        · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(1, 0), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(0, 2), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(2, 1), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(0, 4), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(4, 1), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(0, 5), by decide⟩, rfl⟩
        · exact ⟨Quotient.mk _ ⟨(5, 1), by decide⟩, rfl⟩
      rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φF ⟨hinj, hsurj⟩), Nat.card_fin]
    rw [hV, hE, hF, hD]; rfl

/-- `m1PlanarMap` is a maximal planar graph (`IsMPG`). -/
theorem isMPG_m1PlanarMap : IsMPG m1PlanarMap := by
  have hcard : 3 ≤ Nat.card (Fin 6) := by rw [Nat.card_fin]; decide
  have h2 : M1Graph.IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    refine ⟨by decide, fun w ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0
      let r₀ : ({(0 : Fin 6)}ᶜ : Set (Fin 6)) := ⟨1, by decide⟩
      have h1 : ∀ x : ({(0 : Fin 6)}ᶜ : Set (Fin 6)),
          (M1Graph.induce ({(0 : Fin 6)}ᶜ : Set (Fin 6))).Reachable r₀ x := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact (hx rfl).elim
        · exact .refl _
        · exact SimpleGraph.Adj.reachable (show M1Graph.Adj 1 2 by decide)
        · exact SimpleGraph.Adj.reachable (show M1Graph.Adj 1 3 by decide)
        · exact SimpleGraph.Adj.reachable (show M1Graph.Adj 1 4 by decide)
        · exact SimpleGraph.Adj.reachable (show M1Graph.Adj 1 5 by decide)
      exact (connected_iff _).mpr ⟨fun x y ↦ (h1 x).symm.trans (h1 y), ⟨r₀⟩⟩
    · let r₀ : ({w}ᶜ : Set (Fin 6)) := ⟨0, Ne.symm hw0⟩
      have h0 : ∀ x : ({w}ᶜ : Set (Fin 6)),
          (M1Graph.induce ({w}ᶜ : Set (Fin 6))).Reachable r₀ x := by
        rintro ⟨x, _⟩
        by_cases hx0 : x = 0
        · subst hx0; exact .refl _
        · have hadj : M1Graph.Adj 0 x := by revert hx0; fin_cases x <;> decide
          exact SimpleGraph.Adj.reachable hadj
      exact (connected_iff _).mpr ⟨fun x y ↦ (h0 x).symm.trans (h0 y), ⟨r₀⟩⟩
  have hpow3 : ∀ d : M1Graph.Dart, (m1PlanarMap.facePerm ^ 3) d = d := by decide
  refine ⟨hcard, h2, fun d ↦ ?_⟩
  have hge3 := three_le_minimalPeriod_facePerm h2 m1PlanarMap d
  have hp3 : Function.IsPeriodicPt m1PlanarMap.facePerm 3 d := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hpow3 d
  have hle3 := hp3.minimalPeriod_le (by decide)
  omega

/-- `M1Graph` is `4`-colorable (`RGB2_nolineno.tex:845`, coloring edge `01` red:
`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3, 4 ↦ 3, 5 ↦ 2`). -/
theorem colorable_four_m1Graph : M1Graph.Colorable 4 := by
  let f : Fin 6 → Fin 4
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 2
  refine ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
  revert hxy; fin_cases x <;> fin_cases y <;> decide

/-- Selected edge `e = (0 → 1)` of `M1Graph` (`a = 0, b = 1, N = 2, S = 3`). -/
def m1Dart : M1Graph.Dart := ⟨(0, 1), by decide⟩

private lemma klein_sub_eq_add_fc (x y : ZMod 2 × ZMod 2) : x - y = x + y := by
  rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
  exact Prod.ext (by rw [sub_eq_add_neg, CharTwo.neg_eq]) (by rw [sub_eq_add_neg, CharTwo.neg_eq])

/-- Explicit Type A `RGBTiling` on `Q₁ = M₁ - {01}` with all four outer edges colored `.blue`. -/
noncomputable def m1TypeABlueTiling :
    RGBTiling (mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart)
      (deleteEdgeOuterDart isMPG_m1PlanarMap m1Dart) := by
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  let φ : Fin 6 → ZMod 2 × ZMod 2
    | 0 => 0
    | 1 => 0
    | 2 => EdgeColor.blue.toKlein
    | 3 => EdgeColor.blue.toKlein
    | 4 => EdgeColor.red.toKlein
    | 5 => EdgeColor.green.toKlein
  have hvalid : ∀ {x y : Fin 6}, (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj x y →
      φ x ≠ φ y := by
    intro x y hxy heq
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
    obtain ⟨hadj, hne01⟩ := hxy
    have h0_ne : ∀ c : EdgeColor, (0 : ZMod 2 × ZMod 2) ≠ c.toKlein :=
      fun c h ↦ c.toKlein_ne_zero h.symm
    have hc_ne : ∀ {c₁ c₂ : EdgeColor}, c₁ ≠ c₂ → c₁.toKlein ≠ c₂.toKlein :=
      fun h12 h ↦ h12 (EdgeColor.toKlein_injective h)
    fin_cases x <;> fin_cases y
    all_goals first
      | exact absurd hadj (by decide)
      | exact hne01 rfl
      | exact hne01 Sym2.eq_swap
      | exact h0_ne _ heq
      | exact (h0_ne _ heq.symm)
      | exact hc_ne (by decide) heq
  exact hsemi.rgbTilingOfColoringFour
    (Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ v))
      fun hxy h ↦ hvalid hxy (fin4EquivKlein.symm.injective h))

private lemma m1TypeABlueTiling_outer :
    let Q₁ := mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
    let d_out₁ := deleteEdgeOuterDart isMPG_m1PlanarMap m1Dart
    m1TypeABlueTiling.color (outerEdge Q₁ d_out₁ 0) = .blue ∧
    m1TypeABlueTiling.color (outerEdge Q₁ d_out₁ 1) = .blue ∧
    m1TypeABlueTiling.color (outerEdge Q₁ d_out₁ 2) = .blue ∧
    m1TypeABlueTiling.color (outerEdge Q₁ d_out₁ 3) = .blue := by
  intro Q₁ d_out₁
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  obtain ⟨he0, he1, he2, he3⟩ :=
    outerEdges_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  have hN : (m1PlanarMap.facePerm m1Dart).snd = 2 := by decide
  have hS : (m1PlanarMap.facePerm m1Dart.symm).snd = 3 := by decide
  rw [hS] at he0 he1; rw [hN] at he2 he3
  have hadj03 : (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj 0 3 := by
    rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have hadj31 : (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj 3 1 := by
    rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have hadj12 : (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj 1 2 := by
    rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have hadj20 : (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj 2 0 := by
    rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply EdgeColor.toKlein_injective
    rw [he0, show s(m1Dart.toProd.1, (3 : Fin 6)) = s(0, 3) from rfl]
    dsimp only [m1TypeABlueTiling]
    rw [IsSemiMPG.rgbTilingOfColoringFour_toKlein _ _ hadj03]
    change fin4EquivKlein (fin4EquivKlein.symm EdgeColor.blue.toKlein) -
      fin4EquivKlein (fin4EquivKlein.symm 0) = EdgeColor.blue.toKlein
    rw [fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply, sub_zero]
  · apply EdgeColor.toKlein_injective
    rw [he1, show s((3 : Fin 6), m1Dart.toProd.2) = s(3, 1) from rfl]
    dsimp only [m1TypeABlueTiling]
    rw [IsSemiMPG.rgbTilingOfColoringFour_toKlein _ _ hadj31]
    change fin4EquivKlein (fin4EquivKlein.symm 0) -
      fin4EquivKlein (fin4EquivKlein.symm EdgeColor.blue.toKlein) = EdgeColor.blue.toKlein
    rw [fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply, klein_sub_eq_add_fc,
      zero_add]
  · apply EdgeColor.toKlein_injective
    rw [he2, show s(m1Dart.toProd.2, (2 : Fin 6)) = s(1, 2) from rfl]
    dsimp only [m1TypeABlueTiling]
    rw [IsSemiMPG.rgbTilingOfColoringFour_toKlein _ _ hadj12]
    change fin4EquivKlein (fin4EquivKlein.symm EdgeColor.blue.toKlein) -
      fin4EquivKlein (fin4EquivKlein.symm 0) = EdgeColor.blue.toKlein
    rw [fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply, sub_zero]
  · apply EdgeColor.toKlein_injective
    rw [he3, show s((2 : Fin 6), m1Dart.toProd.1) = s(2, 0) from rfl]
    dsimp only [m1TypeABlueTiling]
    rw [IsSemiMPG.rgbTilingOfColoringFour_toKlein _ _ hadj20]
    change fin4EquivKlein (fin4EquivKlein.symm 0) -
      fin4EquivKlein (fin4EquivKlein.symm EdgeColor.blue.toKlein) = EdgeColor.blue.toKlein
    rw [fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply, klein_sub_eq_add_fc,
      zero_add]

/-- **Uniqueness of `\mathcal{BT}_{4b}(M₁ - {e})` (`|\mathcal{BT}_{4b}(Q₁)| = 1`,
`RGB2_nolineno.tex:845`)**: the only all-blue boundary `R`-tiling without odd cycles on
`Q₁ = M₁ - {01}` is `{{0, 2}, {1, 2}, {0, 3}, {1, 3}, {4, 5}}`. -/
theorem m1_bt4b_eq_singleton :
    let Q₁ := mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
    let d_out₁ := deleteEdgeOuterDart isMPG_m1PlanarMap m1Dart
    {T_b : Set (Sym2 (Fin 6)) | IsBT4b Q₁ d_out₁ T_b} =
      {({s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(4, 5)} : Set (Sym2 (Fin 6)))} := by
  intro Q₁ d_out₁
  let H := M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  obtain ⟨he0, he1, he2, he3⟩ :=
    outerEdges_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  have hN : (m1PlanarMap.facePerm m1Dart).snd = 2 := by decide
  have hS : (m1PlanarMap.facePerm m1Dart.symm).snd = 3 := by decide
  rw [hS] at he0 he1; rw [hN] at he2 he3
  have huniq : ∀ T_b : Set (Sym2 (Fin 6)), IsBT4b Q₁ d_out₁ T_b →
      T_b = {s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(4, 5)} := by
    rintro T_b ⟨hrts, hm0, hm1, hm2, hm3⟩
    obtain ⟨hrt, hbip⟩ := (isRTilingStar_iff Q₁ d_out₁ T_b).mp hrts
    rw [he0, show s(m1Dart.toProd.1, (3 : Fin 6)) = s(0, 3) from rfl] at hm0
    rw [he1, show s((3 : Fin 6), m1Dart.toProd.2) = s(3, 1) from rfl] at hm1
    rw [he2, show s(m1Dart.toProd.2, (2 : Fin 6)) = s(1, 2) from rfl] at hm2
    rw [he3, show s((2 : Fin 6), m1Dart.toProd.1) = s(2, 0) from rfl] at hm3
    obtain ⟨hsub, g, hg⟩ := (isGrandRTiling_iff H T_b).mp (hsemi.isGrandRTiling hrt)
    have h03 : H.Adj 0 3 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h31 : H.Adj 3 1 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h12 : H.Adj 1 2 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h20 : H.Adj 2 0 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h04 : H.Adj 0 4 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h42 : H.Adj 4 2 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h05 : H.Adj 0 5 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h53 : H.Adj 5 3 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have h45 : H.Adj 4 5 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
    have hg3 : g 3 = g 0 := ((hg h03).mp hm0).symm
    have hg1 : g 1 = g 0 := ((hg h31).mp hm1).symm.trans hg3
    have hg2 : g 2 = g 0 := ((hg h12).mp hm2).symm.trans hg1
    have hg4_ne : g 4 ≠ g 0 := fun h40 ↦ by
      have hm04 : (edgeSubgraph H T_b).Adj 0 4 := edgeSubgraph_adj.mpr ⟨h04, (hg h04).mpr h40.symm⟩
      have hm42 : (edgeSubgraph H T_b).Adj 4 2 :=
        edgeSubgraph_adj.mpr ⟨h42, (hg h42).mpr (h40.trans hg2.symm)⟩
      have hm20 : (edgeSubgraph H T_b).Adj 2 0 := edgeSubgraph_adj.mpr ⟨h20, hm3⟩
      have hev := even_length_of_colorable_two hbip (.cons hm04 (.cons hm42 (.cons hm20 .nil)))
      have hlen : (Walk.cons hm04 (.cons hm42 (.cons hm20 .nil))).length = 3 := rfl
      rw [hlen] at hev
      exact absurd hev (by decide)
    have hg5_ne : g 5 ≠ g 0 := fun h50 ↦ by
      have hm05 : (edgeSubgraph H T_b).Adj 0 5 := edgeSubgraph_adj.mpr ⟨h05, (hg h05).mpr h50.symm⟩
      have hm53 : (edgeSubgraph H T_b).Adj 5 3 :=
        edgeSubgraph_adj.mpr ⟨h53, (hg h53).mpr (h50.trans hg3.symm)⟩
      have hm30 : (edgeSubgraph H T_b).Adj 3 0 :=
        edgeSubgraph_adj.mpr ⟨h03.symm, by simpa [Sym2.eq_swap] using hm0⟩
      have hev := even_length_of_colorable_two hbip (.cons hm05 (.cons hm53 (.cons hm30 .nil)))
      have hlen : (Walk.cons hm05 (.cons hm53 (.cons hm30 .nil))).length = 3 := rfl
      rw [hlen] at hev
      exact absurd hev (by decide)
    have hz2 : ∀ z0 z4 z5 : ZMod 2, z4 ≠ z0 → z5 ≠ z0 → z4 = z5 := by decide
    have hg45 : g 4 = g 5 := hz2 (g 0) (g 4) (g 5) hg4_ne hg5_ne
    have hg_eq : ∀ i : Fin 6, g i = if i = 4 ∨ i = 5 then g 4 else g 0 := fun i ↦ by
      fin_cases i
      · rfl
      · exact hg1
      · exact hg2
      · exact hg3
      · rfl
      · exact hg45.symm
    have hiff_part : ∀ x y : Fin 6, M1Graph.Adj x y → s(x, y) ≠ s((0 : Fin 6), 1) →
        ((x = 4 ∨ x = 5 ↔ y = 4 ∨ y = 5) ↔
          (s(x, y) = s(0, 2) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(0, 3) ∨
            s(x, y) = s(1, 3) ∨ s(x, y) = s(4, 5))) := by decide
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hxy : H.Adj x y
    · rw [hg hxy, hg_eq x, hg_eq y]
      have hite_iff : ((if x = 4 ∨ x = 5 then g 4 else g 0) =
          (if y = 4 ∨ y = 5 then g 4 else g 0)) ↔ (x = 4 ∨ x = 5 ↔ y = 4 ∨ y = 5) := by
        by_cases hx : x = 4 ∨ x = 5 <;> by_cases hy : y = 4 ∨ y = 5 <;>
          simp [hx, hy, hg4_ne, hg4_ne.symm]
      rw [hite_iff]
      obtain ⟨hM, hne01⟩ := (deleteEdges_adj.mp hxy)
      exact hiff_part x y hM (Set.mem_singleton_iff.not.mp hne01)
    · constructor
      · intro hm; exact (hxy (hsub hm)).elim
      · intro hmem
        exfalso; apply hxy
        rcases hmem with h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          first | exact h20.symm | exact h20 | exact h12 | exact h12.symm |
                  exact h03 | exact h03.symm | exact h31.symm | exact h31 |
                  exact h45 | exact h45.symm
  obtain ⟨hb0, hb1, hb2, hb3⟩ := m1TypeABlueTiling_outer
  have hex : IsBT4b Q₁ d_out₁ (m1TypeABlueTiling.colorSet .blue) :=
    ⟨hsemi.isRTilingStar_colorSet m1TypeABlueTiling .blue,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 0, hb0⟩,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 1, hb1⟩,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 2, hb2⟩,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 3, hb3⟩⟩
  ext T_b
  simp only [Set.mem_singleton_iff]
  exact ⟨huniq T_b, fun h ↦ by rw [h, ← huniq _ hex]; exact hex⟩

/-- **`M₁` Satisfies `HasTypeASyndrome` Along `m1Dart` (`RGB2_nolineno.tex:844-846`)**:
`\mathcal{BT}_{4b}(M₁ - {e})` is nonempty, and every `RGBTiling` extending its unique member has
both a `.red` simple path and a `.green` simple path of length `2` between `0` and `1`. -/
theorem hasTypeASyndrome_m1PlanarMap :
    HasTypeASyndrome isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart := by
  let Q₁ := mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  let d_out₁ := deleteEdgeOuterDart isMPG_m1PlanarMap m1Dart
  let H := M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  obtain ⟨hb0, hb1, hb2, hb3⟩ := m1TypeABlueTiling_outer
  refine ⟨⟨m1TypeABlueTiling.colorSet .blue,
    hsemi.isRTilingStar_colorSet m1TypeABlueTiling .blue,
    (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 0, hb0⟩,
    (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 1, hb1⟩,
    (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 2, hb2⟩,
    (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 3, hb3⟩⟩, ?_⟩
  intro T_b hTb T_rgb hset
  have hTb_eq : T_b = {s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(4, 5)} := by
    have hm : T_b ∈ ({S | IsBT4b Q₁ d_out₁ S} : Set (Set (Sym2 (Fin 6)))) := hTb
    rwa [m1_bt4b_eq_singleton, Set.mem_singleton_iff] at hm
  rw [← hset] at hTb_eq
  obtain ⟨φ, hφ⟩ := hsemi.exists_klein_coloring_of_rgbTiling T_rgb
  have h03 : H.Adj 0 3 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have h13 : H.Adj 1 3 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have h04 : H.Adj 0 4 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have h14 : H.Adj 1 4 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have h05 : H.Adj 0 5 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have h15 : H.Adj 1 5 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have h45 : H.Adj 4 5 := by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have hc03 : T_rgb.color s(0, 3) = .blue := by
    have hm : s((0 : Fin 6), 3) ∈ T_rgb.colorSet .blue := by rw [hTb_eq]; simp
    exact ((T_rgb.mem_colorSet .blue _).mp hm).2
  have hc13 : T_rgb.color s(1, 3) = .blue := by
    have hm : s((1 : Fin 6), 3) ∈ T_rgb.colorSet .blue := by rw [hTb_eq]; simp
    exact ((T_rgb.mem_colorSet .blue _).mp hm).2
  have hc45 : T_rgb.color s(4, 5) = .blue := by
    have hm : s((4 : Fin 6), 5) ∈ T_rgb.colorSet .blue := by rw [hTb_eq]; simp
    exact ((T_rgb.mem_colorSet .blue _).mp hm).2
  have hc04_nb : T_rgb.color s(0, 4) ≠ .blue := fun hb ↦ by
    have hm : s((0 : Fin 6), 4) ∈ T_rgb.colorSet .blue :=
      (T_rgb.mem_colorSet .blue _).mpr ⟨h04, hb⟩
    rw [hTb_eq] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact absurd hm (by decide)
  have hφ01 : φ 0 = φ 1 := by
    have hd0 := hφ h03; have hd1 := hφ h13
    rw [hc03] at hd0; rw [hc13] at hd1
    have heq : φ 3 + φ 0 = φ 3 + φ 1 := by
      rw [← klein_sub_eq_add_fc, ← klein_sub_eq_add_fc, hd0, hd1]
    exact add_left_cancel heq
  have hc14 : T_rgb.color s(1, 4) = T_rgb.color s(0, 4) := EdgeColor.toKlein_injective <| by
    rw [← hφ h14, ← hφ h04, hφ01]
  have hc15 : T_rgb.color s(1, 5) = T_rgb.color s(0, 5) := EdgeColor.toKlein_injective <| by
    rw [← hφ h15, ← hφ h05, hφ01]
  have hklein_mid : ∀ x y z : ZMod 2 × ZMod 2, z + x = y + x + (z + y) := by decide
  have hc05 : T_rgb.color s(0, 5) = EdgeColor.blue.swapOther (T_rgb.color s(0, 4)) :=
    EdgeColor.toKlein_injective <| by
      rw [EdgeColor.swapOther_toKlein hc04_nb, ← hφ h05, ← hφ h04, ← hc45, ← hφ h45,
        klein_sub_eq_add_fc, klein_sub_eq_add_fc, klein_sub_eq_add_fc]
      exact hklein_mid (φ 0) (φ 4) (φ 5)
  have hpath2 : ∀ (w : Fin 6) (c : EdgeColor), w ≠ 0 → w ≠ 1 →
      H.Adj 0 w → H.Adj 1 w → T_rgb.color s(0, w) = c → T_rgb.color s(1, w) = c →
      ∃ P : (T_rgb.colorGraph c).Walk m1Dart.fst m1Dart.snd,
        P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
    intro w c hw0 hw1 h0w h1w hc0w hc1w
    have ha1 : (T_rgb.colorGraph c).Adj 0 w := (T_rgb.colorGraph_adj c 0 w).mpr ⟨h0w, hc0w⟩
    have ha2 : (T_rgb.colorGraph c).Adj w 1 :=
      (T_rgb.colorGraph_adj c w 1).mpr ⟨h1w.symm, by simpa [Sym2.eq_swap] using hc1w⟩
    let P : (T_rgb.colorGraph c).Walk 0 1 := .cons ha1 (.cons ha2 .nil)
    have h01 : (0 : Fin 6) ≠ 1 := by decide
    have hnd : P.support.Nodup := by
      rw [Walk.support_cons, Walk.support_cons, Walk.support_nil,
        List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · rw [List.mem_cons, List.mem_singleton, not_or]; exact ⟨hw0.symm, h01⟩
      · rw [List.mem_singleton]; exact hw1
    exact ⟨P, Walk.isPath_def P |>.mpr hnd, ⟨1, rfl⟩, le_rfl⟩
  rcases hcol4 : T_rgb.color s(0, 4) with _ | _ | _
  · have hc05' : T_rgb.color s(0, 5) = .green := by
      rw [hc05, hcol4]
      exact EdgeColor.swapOther_eq_of_ne (by decide) (by decide) (by decide)
    exact ⟨hpath2 4 .red (by decide) (by decide) h04 h14 hcol4 (hc14.trans hcol4),
      hpath2 5 .green (by decide) (by decide) h05 h15 hc05' (hc15.trans hc05')⟩
  · have hc05' : T_rgb.color s(0, 5) = .red := by
      rw [hc05, hcol4]
      exact EdgeColor.swapOther_eq_of_ne (by decide) (by decide) (by decide)
    exact ⟨hpath2 5 .red (by decide) (by decide) h05 h15 hc05' (hc15.trans hc05'),
      hpath2 4 .green (by decide) (by decide) h04 h14 hcol4 (hc14.trans hcol4)⟩
  · exact (hc04_nb hcol4).elim

/-- **Disproof of Author's Conjecture `thm:4bsufnes` (`RGB2_nolineno.tex:829-853`)**: for every
bound `ω ≥ 6`, `TypeASyndromeConjecture.{u} ω` is **false**, witnessed by lifting `m1PlanarMap`
to `ULift.{u} (Fin 6)`. -/
theorem not_typeASyndromeConjecture.{u} {ω : ℕ} (hω : 6 ≤ ω) :
    ¬ TypeASyndromeConjecture.{u} ω := by
  intro hconj
  classical
  let G' : SimpleGraph (ULift.{u} (Fin 6)) := M1Graph.comap Equiv.ulift
  let iso : M1Graph ≃g G' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let M' : PlanarMap G' := m1PlanarMap.ofIso iso
  have hM' : IsMPG M' := isMPG_m1PlanarMap.ofIso iso
  have hcard4' : 4 ≤ Nat.card (ULift.{u} (Fin 6)) := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_fin]; decide
  have hcard4 : 4 ≤ Nat.card (Fin 6) := by rw [Nat.card_fin]; decide
  have hle' : Nat.card (ULift.{u} (Fin 6)) ≤ ω := by
    rwa [Nat.card_congr Equiv.ulift, Nat.card_fin]
  let d₀' : G'.Dart := PlanarMap.dartEquivOfIso iso m1Dart
  let Q₁ := mpgDeleteEdge isMPG_m1PlanarMap hcard4 m1Dart
  let d_out₁ := deleteEdgeOuterDart isMPG_m1PlanarMap m1Dart
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m1PlanarMap hcard4 m1Dart
  let Q' := mpgDeleteEdge hM' hcard4' d₀'
  let d_out' := deleteEdgeOuterDart hM' d₀'
  let hsemi' := isSemiMPG_mpgDeleteEdge hM' hcard4' d₀'
  have hN1 : (m1PlanarMap.facePerm m1Dart).snd = 2 := by decide
  have hS1 : (m1PlanarMap.facePerm m1Dart.symm).snd = 3 := by decide
  have hN' : (M'.facePerm d₀').snd = ⟨2⟩ := by
    rw [show M'.facePerm d₀' = PlanarMap.dartEquivOfIso iso (m1PlanarMap.facePerm m1Dart) from
      PlanarMap.ofIso_facePerm iso m1PlanarMap m1Dart, PlanarMap.dartEquivOfIso_snd]
    exact congrArg ULift.up hN1
  have hS' : (M'.facePerm d₀'.symm).snd = ⟨3⟩ := by
    have hs : d₀'.symm = PlanarMap.dartEquivOfIso iso m1Dart.symm :=
      PlanarMap.dartEquivOfIso_symm iso m1Dart
    rw [hs, show M'.facePerm (PlanarMap.dartEquivOfIso iso m1Dart.symm) =
        PlanarMap.dartEquivOfIso iso (m1PlanarMap.facePerm m1Dart.symm) from
      PlanarMap.ofIso_facePerm iso m1PlanarMap m1Dart.symm, PlanarMap.dartEquivOfIso_snd]
    exact congrArg ULift.up hS1
  obtain ⟨he0, he1, he2, he3⟩ := outerEdges_mpgDeleteEdge isMPG_m1PlanarMap hcard4 m1Dart
  obtain ⟨he0', he1', he2', he3'⟩ := outerEdges_mpgDeleteEdge hM' hcard4' d₀'
  rw [hS1] at he0 he1; rw [hN1] at he2 he3
  rw [hS'] at he0' he1'; rw [hN'] at he2' he3'
  have hfst0 : d₀'.fst = ⟨0⟩ := PlanarMap.dartEquivOfIso_fst iso m1Dart
  have hsnd0 : d₀'.snd = ⟨1⟩ := PlanarMap.dartEquivOfIso_snd iso m1Dart
  have hadj_lift : ∀ {x y : Fin 6}, (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj x y ↔
      (G'.deleteEdges {s(d₀'.fst, d₀'.snd)}).Adj ⟨x⟩ ⟨y⟩ := fun {x y} ↦ by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, hfst0, hsnd0, ULift.up_inj]
    exact Iff.rfl
  have hsynd : HasTypeASyndrome hM' hcard4' d₀' := by
    refine ⟨?_, ?_⟩
    · obtain ⟨C₀, hC₀⟩ := hsemi.exists_coloringFour_of_rgbTiling m1TypeABlueTiling
      let C' : (G'.deleteEdges {s(d₀'.fst, d₀'.snd)}).Coloring (Fin 4) :=
        Coloring.mk (fun v ↦ C₀ v.down) fun {x y} hxy ↦
          C₀.valid ((hadj_lift).mpr (by simpa using hxy))
      let T' := hsemi'.rgbTilingOfColoringFour C'
      have hcol_eq : ∀ {x y : Fin 6}, (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj x y →
          T'.color s(⟨x⟩, ⟨y⟩) = m1TypeABlueTiling.color s(x, y) := fun hxy ↦ by
        apply EdgeColor.toKlein_injective
        rw [hsemi'.rgbTilingOfColoringFour_toKlein C' (hadj_lift.mp hxy), ← hC₀,
          hsemi.rgbTilingOfColoringFour_toKlein C₀ hxy]
        rfl
      obtain ⟨hb0, hb1, hb2, hb3⟩ := m1TypeABlueTiling_outer
      refine ⟨T'.colorSet .blue, hsemi'.isRTilingStar_colorSet T' .blue, ?_, ?_, ?_, ?_⟩
      · refine (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q' d_out' 0, ?_⟩
        rw [he0', show s(d₀'.fst, (⟨3⟩ : ULift.{u} (Fin 6))) = s(⟨0⟩, ⟨3⟩) from by rw [hfst0]]
        exact (hcol_eq (by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩)).trans
          (by change m1TypeABlueTiling.color s(m1Dart.fst, 3) = .blue; rw [← he0]; exact hb0)
      · refine (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q' d_out' 1, ?_⟩
        rw [he1', show s((⟨3⟩ : ULift.{u} (Fin 6)), d₀'.snd) = s(⟨3⟩, ⟨1⟩) from by rw [hsnd0]]
        exact (hcol_eq (by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩)).trans
          (by change m1TypeABlueTiling.color s(3, m1Dart.snd) = .blue; rw [← he1]; exact hb1)
      · refine (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q' d_out' 2, ?_⟩
        rw [he2', show s(d₀'.snd, (⟨2⟩ : ULift.{u} (Fin 6))) = s(⟨1⟩, ⟨2⟩) from by rw [hsnd0]]
        exact (hcol_eq (by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩)).trans
          (by change m1TypeABlueTiling.color s(m1Dart.snd, 2) = .blue; rw [← he2]; exact hb2)
      · refine (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q' d_out' 3, ?_⟩
        rw [he3', show s((⟨2⟩ : ULift.{u} (Fin 6)), d₀'.fst) = s(⟨2⟩, ⟨0⟩) from by rw [hfst0]]
        exact (hcol_eq (by rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩)).trans
          (by change m1TypeABlueTiling.color s(2, m1Dart.fst) = .blue; rw [← he3]; exact hb3)
    · rintro T_b' ⟨hrt_star, hm0', hm1', hm2', hm3'⟩ T_rgb' rfl
      obtain ⟨hrt', hbip'⟩ := (isRTilingStar_iff Q' d_out' _).mp hrt_star
      obtain ⟨_, g', hg'⟩ := (isGrandRTiling_iff _ _).mp (hsemi'.isGrandRTiling hrt')
      let T_b : Set (Sym2 (Fin 6)) := {e | e.map Equiv.ulift.symm ∈ T_rgb'.colorSet .blue}
      have hgrand : IsGrandRTiling (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}) T_b :=
        (isGrandRTiling_iff _ _).mpr ⟨fun e he ↦ by
            induction e using Sym2.ind with | _ x y =>
            exact hadj_lift.mpr (hrt'.subset_edgeSet he),
          fun x ↦ g' ⟨x⟩, fun u v huv ↦ hg' (hadj_lift.mp huv)⟩
      have hgrand_sub := ((isGrandRTiling_iff _ _).mp hgrand).1
      have hbip :
          (edgeSubgraph (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}) T_b).Colorable 2 :=
        ⟨hbip'.some.comap ⟨Equiv.ulift.symm, fun {x y} hxy ↦
          let ⟨h1, h2⟩ := edgeSubgraph_adj.mp hxy
          edgeSubgraph_adj.mpr ⟨hadj_lift.mp h1, h2⟩⟩⟩
      obtain ⟨C_r, hC_r⟩ := exists_coloring_four_of_isGrandRTiling hgrand hbip
      have hTb_eq : (hsemi.rgbTilingOfColoringFour C_r).colorSet .red = T_b := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [RGBTiling.mem_colorSet, mem_edgeSet]
        refine ⟨fun ⟨hxy, hc⟩ ↦ (hC_r hxy).mpr ?_, fun he ↦ ?_⟩
        · rw [← hsemi.rgbTilingOfColoringFour_toKlein C_r hxy, hc]
        · have hxy := hgrand_sub he
          exact ⟨hxy, EdgeColor.toKlein_injective <| by
            rw [hsemi.rgbTilingOfColoringFour_toKlein C_r hxy]; exact (hC_r hxy).mp he⟩
      have hrt : IsRTilingStar Q₁ d_out₁ T_b :=
        hTb_eq ▸ hsemi.isRTilingStar_colorSet (hsemi.rgbTilingOfColoringFour C_r) .red
      have hm_lift : ∀ a b : Fin 6, s(a, b) ∈ T_b ↔ s((⟨a⟩ : ULift.{u} (Fin 6)), ⟨b⟩) ∈
          T_rgb'.colorSet .blue := fun _ _ ↦ Iff.rfl
      have hs03 : s((⟨m1Dart.fst⟩ : ULift.{u} (Fin 6)), ⟨3⟩) = outerEdge Q' d_out' 0 := by
        rw [he0', hfst0]; rfl
      have hs31 : s((⟨3⟩ : ULift.{u} (Fin 6)), ⟨m1Dart.snd⟩) = outerEdge Q' d_out' 1 := by
        rw [he1', hsnd0]; rfl
      have hs12 : s((⟨m1Dart.snd⟩ : ULift.{u} (Fin 6)), ⟨2⟩) = outerEdge Q' d_out' 2 := by
        rw [he2', hsnd0]; rfl
      have hs20 : s((⟨2⟩ : ULift.{u} (Fin 6)), ⟨m1Dart.fst⟩) = outerEdge Q' d_out' 3 := by
        rw [he3', hfst0]; rfl
      have hTb : IsBT4b Q₁ d_out₁ T_b := by
        refine ⟨hrt, ?_, ?_, ?_, ?_⟩
        · rw [he0]; exact (hm_lift _ _).mpr (hs03 ▸ hm0')
        · rw [he1]; exact (hm_lift _ _).mpr (hs31 ▸ hm1')
        · rw [he2]; exact (hm_lift _ _).mpr (hs12 ▸ hm2')
        · rw [he3]; exact (hm_lift _ _).mpr (hs20 ▸ hm3')
      obtain ⟨φ', hφ'⟩ := hsemi'.exists_klein_coloring_of_rgbTiling T_rgb'
      let C_m1 : (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Coloring (Fin 4) :=
        Coloring.mk (fun x ↦ fin4EquivKlein.symm (φ' ⟨x⟩)) fun {x y} hxy h ↦ by
          have hd := hφ' (hadj_lift.mp hxy)
          rw [fin4EquivKlein.symm.injective h, sub_self] at hd
          exact EdgeColor.toKlein_ne_zero _ hd.symm
      let T_rgb := hsemi.rgbTilingOfColoringFour C_m1
      have hcol_eq : ∀ {x y : Fin 6}, (M1Graph.deleteEdges {s(m1Dart.fst, m1Dart.snd)}).Adj x y →
          T_rgb.color s(x, y) = T_rgb'.color s(⟨x⟩, ⟨y⟩) := fun hxy ↦
        EdgeColor.toKlein_injective <| by
          rw [hsemi.rgbTilingOfColoringFour_toKlein C_m1 hxy, ← hφ' (hadj_lift.mp hxy)]
          change fin4EquivKlein (fin4EquivKlein.symm (φ' _)) -
            fin4EquivKlein (fin4EquivKlein.symm (φ' _)) = _
          rw [fin4EquivKlein.apply_symm_apply, fin4EquivKlein.apply_symm_apply]
      have hset : T_rgb.colorSet .blue = T_b := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [RGBTiling.mem_colorSet, mem_edgeSet]
        refine ⟨fun ⟨hxy, hc⟩ ↦ (hm_lift x y).mpr <| (T_rgb'.mem_colorSet .blue _).mpr
            ⟨hadj_lift.mp hxy, (hcol_eq hxy).symm.trans hc⟩,
          fun he ↦ ⟨hgrand_sub he, (hcol_eq (hgrand_sub he)).trans
            ((T_rgb'.mem_colorSet .blue _).mp ((hm_lift x y).mp he)).2⟩⟩
      obtain ⟨⟨Pr, hPr_p, hPr_e, hPr_ge⟩, ⟨Pg, hPg_p, hPg_e, hPg_ge⟩⟩ :=
        hasTypeASyndrome_m1PlanarMap.2 T_b hTb T_rgb hset
      let mapWalk (c : EdgeColor) :
          (T_rgb.colorGraph c) →g (T_rgb'.colorGraph c) :=
        ⟨Equiv.ulift.symm, fun {x y} hxy ↦ by
          obtain ⟨h1, h2⟩ := (T_rgb.colorGraph_adj c x y).mp hxy
          exact (T_rgb'.colorGraph_adj c ⟨x⟩ ⟨y⟩).mpr ⟨hadj_lift.mp h1, (hcol_eq h1).symm.trans h2⟩⟩
      have hm_fst (c : EdgeColor) : (mapWalk c) m1Dart.fst = d₀'.fst := hfst0.symm
      have hm_snd (c : EdgeColor) : (mapWalk c) m1Dart.snd = d₀'.snd := hsnd0.symm
      have hinj (c : EdgeColor) : Function.Injective (mapWalk c) := Equiv.ulift.symm.injective
      exact ⟨⟨(Pr.map (mapWalk .red)).copy (hm_fst .red) (hm_snd .red),
          (Walk.isPath_def _).mpr (by
            rw [Walk.support_copy, Walk.support_map]
            exact hPr_p.support_nodup.map (hinj .red)),
          by rw [Walk.length_copy, Walk.length_map]; exact hPr_e,
          by rw [Walk.length_copy, Walk.length_map]; exact hPr_ge⟩,
        ⟨(Pg.map (mapWalk .green)).copy (hm_fst .green) (hm_snd .green),
          (Walk.isPath_def _).mpr (by
            rw [Walk.support_copy, Walk.support_map]
            exact hPg_p.support_nodup.map (hinj .green)),
          by rw [Walk.length_copy, Walk.length_map]; exact hPg_e,
          by rw [Walk.length_copy, Walk.length_map]; exact hPg_ge⟩⟩
  have hEP := (hconj (ULift.{u} (Fin 6)) G' M' hM' hcard4' hle').mp ⟨d₀', hsynd⟩
  exact hEP.not_colorable_four ⟨colorable_four_m1Graph.some.comap iso.symm.toHom⟩

/-- **Disproof of `thm:4bsufnes` at Any Extremum Order `ω = |EP|`**: if `M₀` is any extremum
non-`4`-colorable MPG on `V₀`, then `¬ TypeASyndromeConjecture.{u} (Nat.card V₀)`. -/
theorem not_typeASyndromeConjecture_of_ep.{u, v} {V₀ : Type v} [Finite V₀]
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP : IsExtremumNon4ColorableMPG M₀) :
    ¬ TypeASyndromeConjecture.{u} (Nat.card V₀) :=
  not_typeASyndromeConjecture (six_le_card_of_ep hEP)

/-- **Unconditional Concrete `1 : 2` Switching Witness on `Q₁ = M₁ - {01}`**: `m1TypeABlueTiling`
is an inhabited Type A tiling on the concrete `6`-vertex `4`-semi-MPG `Q₁` whose two non-blue North
component switches yield **two distinct** Type B tilings of `Q₁`. -/
theorem m1_exists_two_distinct_typeB_switches :
    let Q₁ := mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
    let d_out₁ := deleteEdgeOuterDart isMPG_m1PlanarMap m1Dart
    let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
    let N := ((Q₁.facePerm ^ 3) d_out₁).fst
    m1TypeABlueTiling.IsTypeA ∧
    ∃ c₁ c₂ : EdgeColor, c₁ ≠ c₂ ∧ c₁ ≠ .blue ∧ c₂ ≠ .blue ∧
      (hsemi.switchComponent N c₁ m1TypeABlueTiling).IsTypeB ∧
      (hsemi.switchComponent N c₂ m1TypeABlueTiling).IsTypeB ∧
      hsemi.switchComponent N c₁ m1TypeABlueTiling ≠
        hsemi.switchComponent N c₂ m1TypeABlueTiling := by
  intro Q₁ d_out₁ hsemi N
  obtain ⟨hb0, hb1, hb2, hb3⟩ := m1TypeABlueTiling_outer
  obtain ⟨_, hsynd⟩ := hasTypeASyndrome_m1PlanarMap
  obtain ⟨⟨Pr, _, _, _⟩, ⟨Pg, _, _, _⟩⟩ := hsynd (m1TypeABlueTiling.colorSet .blue)
    ⟨hsemi.isRTilingStar_colorSet m1TypeABlueTiling .blue,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 0, hb0⟩,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 1, hb1⟩,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 2, hb2⟩,
     (m1TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 3, hb3⟩⟩
    m1TypeABlueTiling rfl
  obtain ⟨hv0, _, hv2, _⟩ :=
    mpgDeleteEdge_outer_verts isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  have hchains : ∀ c : EdgeColor, c ≠ .blue →
      (m1TypeABlueTiling.colorGraph c).Reachable d_out₁.fst ((Q₁.facePerm ^ 2) d_out₁).fst := by
    intro c hc; rw [hv0, hv2]
    cases c
    · exact ⟨Pr⟩
    · exact ⟨Pg⟩
    · exact (hc rfl).elim
  exact ⟨(m1TypeABlueTiling.isTypeA_iff).mpr ⟨.blue, hb0, hb1, hb2, hb3⟩,
    hsemi.exists_two_distinct_typeB_switches m1TypeABlueTiling ⟨hb0, hb1, hb2, hb3⟩ hchains⟩

/-- **Unconditional Concrete Inequality `#Type A ≠ #Type B` on `Q₁ = M₁ - {01}`**: on the concrete
`6`-vertex `4`-semi-MPG `Q₁`, Type A tilings are nonempty and `2 * #Type A ≤ #Type B`, hence
`#Type A ≠ #Type B`. -/
theorem m1_ncard_typeA_ne_ncard_typeB :
    let Q₁ := mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
    let d_out₁ := deleteEdgeOuterDart isMPG_m1PlanarMap m1Dart
    0 < {T : RGBTiling Q₁ d_out₁ | T.IsTypeA}.ncard ∧
    2 * {T : RGBTiling Q₁ d_out₁ | T.IsTypeA}.ncard ≤
      {T : RGBTiling Q₁ d_out₁ | T.IsTypeB}.ncard ∧
    {T : RGBTiling Q₁ d_out₁ | T.IsTypeA}.ncard ≠
      {T : RGBTiling Q₁ d_out₁ | T.IsTypeB}.ncard := by
  classical
  intro Q₁ d_out₁
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  let N := ((Q₁.facePerm ^ 3) d_out₁).fst
  let _ : Fintype (RGBTiling Q₁ d_out₁) := Fintype.ofFinite _
  let FA : Finset (RGBTiling Q₁ d_out₁) := Finset.univ.filter RGBTiling.IsTypeA
  let FB : Finset (RGBTiling Q₁ d_out₁) := Finset.univ.filter RGBTiling.IsTypeB
  have hncardA : {T : RGBTiling Q₁ d_out₁ | T.IsTypeA}.ncard = FA.card := by
    rw [← Set.ncard_coe_finset FA]; congr 1; ext T
    simp only [FA, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hncardB : {T : RGBTiling Q₁ d_out₁ | T.IsTypeB}.ncard = FB.card := by
    rw [← Set.ncard_coe_finset FB]; congr 1; ext T
    simp only [FB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [hncardA, hncardB]
  obtain ⟨hb0, hb1, hb2, hb3⟩ := m1TypeABlueTiling_outer
  have hposA : 0 < FA.card := Finset.card_pos.mpr
    ⟨m1TypeABlueTiling, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (m1TypeABlueTiling.isTypeA_iff).mpr ⟨.blue, hb0, hb1, hb2, hb3⟩⟩⟩
  obtain ⟨_, hsynd⟩ := hasTypeASyndrome_m1PlanarMap
  obtain ⟨hv0, _, hv2, _⟩ :=
    mpgDeleteEdge_outer_verts isMPG_m1PlanarMap (by rw [Nat.card_fin]; decide) m1Dart
  have hreach_of_typeA : ∀ {T : RGBTiling Q₁ d_out₁} {c : EdgeColor},
      T.IsTypeA → T.AvoidsOuter c →
      (T.colorGraph c).Reachable d_out₁.fst ((Q₁.facePerm ^ 2) d_out₁).fst := by
    intro T c hTA hav
    obtain ⟨c₀, h0, h1, h2, h3⟩ := (T.isTypeA_iff).mp hTA
    let σ : Perm EdgeColor := Equiv.swap c₀ .blue
    let T' := T.permute σ
    have hc_nb : σ c ≠ .blue := fun heq ↦
      (h0 ▸ ((T.avoidsOuter_iff c).mp hav).1)
        (σ.injective (heq.trans (swap_apply_left _ _).symm)).symm
    have hTb' : IsBT4b Q₁ d_out₁ (T'.colorSet .blue) :=
      ⟨hsemi.isRTilingStar_colorSet T' .blue,
       (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 0,
         by rw [T.permute_color_of_mem σ (outerEdge_mem_edgeSet Q₁ d_out₁ 0), h0, swap_apply_left]⟩,
       (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 1,
         by rw [T.permute_color_of_mem σ (outerEdge_mem_edgeSet Q₁ d_out₁ 1), h1, swap_apply_left]⟩,
       (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 2,
         by rw [T.permute_color_of_mem σ (outerEdge_mem_edgeSet Q₁ d_out₁ 2), h2, swap_apply_left]⟩,
       (T'.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₁ d_out₁ 3,
         by rw [T.permute_color_of_mem σ (outerEdge_mem_edgeSet Q₁ d_out₁ 3), h3, swap_apply_left]⟩⟩
    obtain ⟨⟨Pr, _, _, _⟩, ⟨Pg, _, _, _⟩⟩ := hsynd (T'.colorSet .blue) hTb' T' rfl
    have hr' : (T'.colorGraph (σ c)).Reachable m1Dart.fst m1Dart.snd := by
      rcases hσc : σ c with _ | _ | _
      · exact ⟨Pr⟩
      · exact ⟨Pg⟩
      · exact (hc_nb hσc).elim
    have hcg_eq : T'.colorGraph (σ c) = T.colorGraph c := by
      ext x y
      rw [RGBTiling.colorGraph_adj, RGBTiling.colorGraph_adj]
      refine ⟨fun ⟨hxy, hcxy⟩ ↦ ⟨hxy, σ.injective ?_⟩, fun ⟨hxy, hcxy⟩ ↦ ⟨hxy, ?_⟩⟩
      · rwa [T.permute_color_of_mem σ hxy] at hcxy
      · rw [T.permute_color_of_mem σ hxy, hcxy]
    rw [hcg_eq] at hr'
    rw [hv0, hv2]
    exact hr'
  have hle_c : ∀ c : EdgeColor,
      (FA.filter (RGBTiling.AvoidsOuter c)).card ≤ (FB.filter (RGBTiling.AvoidsOuter c)).card := by
    intro c
    refine Finset.card_le_card_of_injOn (fun T ↦ hsemi.switchComponent N c T) ?_ ?_
    · intro T hT
      simp only [FA, FB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      obtain ⟨hTA, hav⟩ := hT
      obtain ⟨c₀, h0, h1, h2, h3⟩ := (T.isTypeA_iff).mp hTA
      obtain ⟨hav', hc0, hc1, hc2, hc3⟩ :=
        hsemi.switchComponent_north_outer c T hav (hreach_of_typeA hTA hav)
      have hc₀_ne : c₀ ≠ c := h0 ▸ ((T.avoidsOuter_iff c).mp hav).1
      exact ⟨((hsemi.switchComponent N c T).isTypeB_iff).mpr
        ⟨c.swapOther c₀, c₀, c.swapOther_ne_self hc₀_ne,
         hc2.trans (congrArg _ h2), hc3.trans (congrArg _ h3),
         hc0.trans h0, hc1.trans h1⟩, hav'⟩
    · intro T₁ _ T₂ _ heq
      have h := congrArg (hsemi.switchComponent N c) heq
      rwa [hsemi.switchComponent_involutive, hsemi.switchComponent_involutive] at h
  have huniv_ec : (Finset.univ : Finset EdgeColor) = {.red, .green, .blue} := by
    ext x; cases x <;> simp
  have hsumA : ∑ c : EdgeColor, (FA.filter (RGBTiling.AvoidsOuter c)).card = 2 * FA.card := by
    have hswap : ∑ c : EdgeColor, (FA.filter (RGBTiling.AvoidsOuter c)).card =
        ∑ T ∈ FA, ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    have htwo : ∀ T ∈ FA,
        ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card = 2 := by
      intro T hT
      obtain ⟨c₀, h0, h1, h2, h3⟩ := (T.isTypeA_iff).mp (Finset.mem_filter.mp hT).2
      have heq_f : (Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c) =
          ({.red, .green, .blue} : Finset EdgeColor).filter (fun c ↦ c₀ ≠ c) := by
        rw [huniv_ec]; ext c; simp only [Finset.mem_filter, RGBTiling.avoidsOuter_iff]
        rw [h0, h1, h2, h3]; tauto
      rw [heq_f]; cases c₀ <;> decide
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumB : ∑ c : EdgeColor, (FB.filter (RGBTiling.AvoidsOuter c)).card = FB.card := by
    have hswap : ∑ c : EdgeColor, (FB.filter (RGBTiling.AvoidsOuter c)).card =
        ∑ T ∈ FB, ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    have hone : ∀ T ∈ FB,
        ((Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c)).card = 1 := by
      intro T hT
      obtain ⟨cN, cS, hne, h2, h3, h0, h1⟩ := (T.isTypeB_iff).mp (Finset.mem_filter.mp hT).2
      have heq_f : (Finset.univ : Finset EdgeColor).filter (fun c ↦ T.AvoidsOuter c) =
          ({.red, .green, .blue} : Finset EdgeColor).filter (fun c ↦ cS ≠ c ∧ cN ≠ c) := by
        rw [huniv_ec]; ext c; simp only [Finset.mem_filter, RGBTiling.avoidsOuter_iff]
        rw [h0, h1, h2, h3]; tauto
      rw [heq_f]; cases cN <;> cases cS <;> first | exact (hne rfl).elim | decide
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
  have h2le : 2 * FA.card ≤ FB.card := by
    calc 2 * FA.card
        = ∑ c : EdgeColor, (FA.filter (RGBTiling.AvoidsOuter c)).card := hsumA.symm
      _ ≤ ∑ c : EdgeColor, (FB.filter (RGBTiling.AvoidsOuter c)).card :=
            Finset.sum_le_sum fun c _ ↦ hle_c c
      _ = FB.card := hsumB
  exact ⟨hposA, h2le, by omega⟩

private def m1Deleted0ColorFun : ({(0 : Fin 6)}ᶜ : Set (Fin 6)) → Fin 4
  | ⟨1, _⟩ => kleinColor1
  | ⟨2, _⟩ => kleinColor2
  | ⟨4, _⟩ => kleinColor3
  | ⟨5, _⟩ => kleinColor4
  | ⟨3, _⟩ => kleinColor2
  | ⟨0, h⟩ => (h rfl).elim

private lemma kleinColor_pairwise_ne :
    kleinColor1 ≠ kleinColor2 ∧ kleinColor1 ≠ kleinColor3 ∧ kleinColor1 ≠ kleinColor4 ∧
    kleinColor2 ≠ kleinColor3 ∧ kleinColor2 ≠ kleinColor4 ∧ kleinColor3 ≠ kleinColor4 := by
  have hk_ne : ∀ (a b : Fin 4), fin4EquivKlein a ≠ fin4EquivKlein b → a ≠ b :=
    fun _ _ h hab ↦ h (congrArg fin4EquivKlein hab)
  refine ⟨hk_ne _ _ ?_, hk_ne _ _ ?_, hk_ne _ _ ?_, hk_ne _ _ ?_, hk_ne _ _ ?_, hk_ne _ _ ?_⟩
  · rw [fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2]
    exact (EdgeColor.toKlein_ne_zero .blue).symm
  · rw [fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor3]
    exact (EdgeColor.toKlein_ne_zero .red).symm
  · rw [fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor4]
    exact (EdgeColor.toKlein_ne_zero .green).symm
  · rw [fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor3]
    exact fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)
  · rw [fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor4]
    exact fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)
  · rw [fin4EquivKlein_kleinColor3, fin4EquivKlein_kleinColor4]
    exact fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)

/-- Standard `4`-coloring `(1, 2, 3, 4, 2)` on `M₁ - {0}` around degree-`5` vertex `0`. -/
def m1Deleted0Coloring :
    (M1Graph.induce ({m1Dart.fst}ᶜ : Set (Fin 6))).Coloring (Fin 4) := by
  obtain ⟨hk12, hk13, hk14, hk23, hk24, hk34⟩ := kleinColor_pairwise_ne
  refine Coloring.mk m1Deleted0ColorFun fun {x y} hxy ↦ ?_
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  have hx' : x ≠ 0 := hx; have hy' : y ≠ 0 := hy
  change M1Graph.Adj x y at hxy
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hx'
    | exact absurd rfl hy'
    | exact absurd hxy (by decide)
    | simp only [m1Deleted0ColorFun, ne_eq, hk12, hk12.symm, hk13, hk13.symm,
        hk14, hk14.symm, hk23, hk23.symm, hk24, hk24.symm, hk34, hk34.symm, not_false_eq_true]

private lemma m1Deleted0Coloring_isStandard :
    Deg5StandardColoring isMPG_m1PlanarMap m1Dart m1Deleted0Coloring := by
  have hv : ∀ i : Fin 5,
      (deg5OuterVert isMPG_m1PlanarMap m1Dart i).1 = ((m1PlanarMap.rot⁻¹ ^ i.1) m1Dart).snd :=
    deg5OuterVert_val isMPG_m1PlanarMap m1Dart
  rw [deg5StandardColoring_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show deg5OuterVert isMPG_m1PlanarMap m1Dart 0 = ⟨1, by decide⟩ from
      Subtype.ext ((hv 0).trans (by decide))]; rfl
  · rw [show deg5OuterVert isMPG_m1PlanarMap m1Dart 1 = ⟨2, by decide⟩ from
      Subtype.ext ((hv 1).trans (by decide))]; rfl
  · rw [show deg5OuterVert isMPG_m1PlanarMap m1Dart 2 = ⟨4, by decide⟩ from
      Subtype.ext ((hv 2).trans (by decide))]; rfl
  · rw [show deg5OuterVert isMPG_m1PlanarMap m1Dart 3 = ⟨5, by decide⟩ from
      Subtype.ext ((hv 3).trans (by decide))]; rfl
  · rw [show deg5OuterVert isMPG_m1PlanarMap m1Dart 4 = ⟨3, by decide⟩ from
      Subtype.ext ((hv 4).trans (by decide))]; rfl

/-- **Unconditional Concrete Witness for the `def:TanglingProperty` L165 Typo Refutation**:
on the concrete `6`-vertex MPG `m1PlanarMap` at degree-`5` vertex `0`, VCS on `rC(v₂)` assigns
`v₂` color `4` and keeps `v₃` at color `3`, making `s(v₂, v₃)` `.blue` and leaving `v₂` and `v₃`
disconnected in `T_rgb'.colorGraph .green`. -/
theorem m1_not_reachable_green_v2_v3_after_vcs_v2 :
    let hcard4 : 4 ≤ Nat.card (Fin 6) := by rw [Nat.card_fin]; decide
    let hSemi := isSemiMPG_deleteVertex isMPG_m1PlanarMap hcard4 m1Dart
    let T_rgb := hSemi.rgbTilingOfColoringFour m1Deleted0Coloring
    let w := deg5OuterVert isMPG_m1PlanarMap m1Dart
    let rC2 := (edgeSubgraph _ (T_rgb.colorSet .red)).connectedComponentMk (w 1)
    let C' := vcsColoring hSemi m1Deleted0Coloring .red rC2
    let T_rgb' := hSemi.rgbTilingOfColoringFour C'
    C' (w 1) = kleinColor4 ∧ C' (w 2) = kleinColor3 ∧ T_rgb'.color s(w 1, w 2) = .blue ∧
    ¬ (T_rgb'.colorGraph .green).Reachable (w 1) (w 2) :=
  not_reachable_green_v2_v3_after_vcs_v2 isMPG_m1PlanarMap
    (by rw [Nat.card_fin]; decide) m1Dart (by decide) m1Deleted0Coloring_isStandard

end CounterexampleM1

/-! ### 4. Explicit `8`-Vertex Counterexample `M₂` (Figure 33, `RGB2_nolineno.tex:843-853`) -/

section CounterexampleM2

/-- The `8`-vertex maximal planar graph `M₂` of Figure 33 (`RGB2_nolineno.tex:843-853`,
`EP_e_diamond_TypeA3.pdf` / `EP_e_diamond_TypeA4.pdf`: `0 = a`, `1 = b`, `2 = N`, `3 = S`,
`4 = w`, `5 = x`, `6 = y`, `7 = z`), with `18` edges and `12` triangular faces. -/
def M2Graph : SimpleGraph (Fin 8) where
  Adj x y := x ≠ y ∧
    s(x, y) ≠ s(2, 3) ∧ s(x, y) ≠ s(2, 7) ∧ s(x, y) ≠ s(3, 4) ∧ s(x, y) ≠ s(3, 5) ∧
    s(x, y) ≠ s(3, 6) ∧ s(x, y) ≠ s(0, 5) ∧ s(x, y) ≠ s(1, 4) ∧ s(x, y) ≠ s(4, 5) ∧
    s(x, y) ≠ s(4, 7) ∧ s(x, y) ≠ s(5, 7)
  symm := ⟨fun _ _ ⟨hne, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
    ⟨hne.symm, fun h ↦ h1 (Sym2.eq_swap.trans h), fun h ↦ h2 (Sym2.eq_swap.trans h),
     fun h ↦ h3 (Sym2.eq_swap.trans h), fun h ↦ h4 (Sym2.eq_swap.trans h),
     fun h ↦ h5 (Sym2.eq_swap.trans h), fun h ↦ h6 (Sym2.eq_swap.trans h),
     fun h ↦ h7 (Sym2.eq_swap.trans h), fun h ↦ h8 (Sym2.eq_swap.trans h),
     fun h ↦ h9 (Sym2.eq_swap.trans h), fun h ↦ h10 (Sym2.eq_swap.trans h)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelM2GraphAdj : DecidableRel M2Graph.Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧
    s(x, y) ≠ s(2, 3) ∧ s(x, y) ≠ s(2, 7) ∧ s(x, y) ≠ s(3, 4) ∧ s(x, y) ≠ s(3, 5) ∧
    s(x, y) ≠ s(3, 6) ∧ s(x, y) ≠ s(0, 5) ∧ s(x, y) ≠ s(1, 4) ∧ s(x, y) ≠ s(4, 5) ∧
    s(x, y) ≠ s(4, 7) ∧ s(x, y) ≠ s(5, 7)))

private def m2RotFun (u v : Fin 8) : Fin 8 :=
  match u.val, v.val with
  | 0, 1 => 3 | 0, 3 => 7 | 0, 7 => 6 | 0, 6 => 4 | 0, 4 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 2 => 5 | 1, 5 => 6 | 1, 6 => 7 | 1, 7 => 3 | 1, 3 => 0
  | 2, 0 => 4 | 2, 4 => 6 | 2, 6 => 5 | 2, 5 => 1 | 2, 1 => 0
  | 3, 0 => 1 | 3, 1 => 7 | 3, 7 => 0
  | 4, 0 => 6 | 4, 6 => 2 | 4, 2 => 0
  | 5, 2 => 6 | 5, 6 => 1 | 5, 1 => 2
  | 6, 2 => 4 | 6, 4 => 0 | 6, 0 => 7 | 6, 7 => 1 | 6, 1 => 5 | 6, 5 => 2
  | 7, 6 => 0 | 7, 0 => 3 | 7, 3 => 1 | 7, 1 => 6
  | _, _ => v

private def m2RotInvFun (u v : Fin 8) : Fin 8 :=
  match u.val, v.val with
  | 0, 3 => 1 | 0, 7 => 3 | 0, 6 => 7 | 0, 4 => 6 | 0, 2 => 4 | 0, 1 => 2
  | 1, 2 => 0 | 1, 5 => 2 | 1, 6 => 5 | 1, 7 => 6 | 1, 3 => 7 | 1, 0 => 3
  | 2, 4 => 0 | 2, 6 => 4 | 2, 5 => 6 | 2, 1 => 5 | 2, 0 => 1
  | 3, 1 => 0 | 3, 7 => 1 | 3, 0 => 7
  | 4, 6 => 0 | 4, 2 => 6 | 4, 0 => 2
  | 5, 6 => 2 | 5, 1 => 6 | 5, 2 => 1
  | 6, 4 => 2 | 6, 0 => 4 | 6, 7 => 0 | 6, 1 => 7 | 6, 5 => 1 | 6, 2 => 5
  | 7, 0 => 6 | 7, 3 => 0 | 7, 1 => 3 | 7, 6 => 1
  | _, _ => v

private def m2FaceId (u v : Fin 8) : Fin 12 :=
  match u.val, v.val with
  | 0, 1 | 1, 2 | 2, 0 => 0 | 1, 0 | 0, 3 | 3, 1 => 1
  | 0, 2 | 2, 4 | 4, 0 => 2 | 4, 2 | 2, 6 | 6, 4 => 3
  | 6, 2 | 2, 5 | 5, 6 => 4 | 5, 2 | 2, 1 | 1, 5 => 5
  | 0, 4 | 4, 6 | 6, 0 => 6 | 5, 1 | 1, 6 | 6, 5 => 7
  | 0, 6 | 6, 7 | 7, 0 => 8 | 6, 1 | 1, 7 | 7, 6 => 9
  | 0, 7 | 7, 3 | 3, 0 => 10 | 7, 1 | 1, 3 | 3, 7 => 11
  | _, _ => 0

private def m2RotPerm : Perm M2Graph.Dart where
  toFun d := ⟨(d.fst, m2RotFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩; revert h; fin_cases u <;> fin_cases v <;> decide⟩
  invFun d := ⟨(d.fst, m2RotInvFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩; revert h; fin_cases u <;> fin_cases v <;> decide⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩; apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩; apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide

private def m2VertRep (u : Fin 8) : M2Graph.Dart :=
  match u.val with
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(1, 0), by decide⟩ | 2 => ⟨(2, 0), by decide⟩
  | 3 => ⟨(3, 0), by decide⟩ | 4 => ⟨(4, 0), by decide⟩ | 5 => ⟨(5, 1), by decide⟩
  | 6 => ⟨(6, 0), by decide⟩ | _ => ⟨(7, 0), by decide⟩

private lemma m2VertRep_fst (u : Fin 8) : (m2VertRep u).fst = u := by
  fin_cases u <;> rfl

private lemma m2RotPerm_sameCycle_rep (d : M2Graph.Dart) :
    m2RotPerm.SameCycle (m2VertRep d.fst) d := by
  have h6 : ∀ d : M2Graph.Dart, d = m2VertRep d.fst ∨ d = m2RotPerm (m2VertRep d.fst) ∨
      d = (m2RotPerm ^ 2) (m2VertRep d.fst) ∨ d = (m2RotPerm ^ 3) (m2VertRep d.fst) ∨
      d = (m2RotPerm ^ 4) (m2VertRep d.fst) ∨ d = (m2RotPerm ^ 5) (m2VertRep d.fst) := by decide
  rcases h6 d with h | h | h | h | h | h
  exacts [⟨0, h.symm⟩, ⟨1, by rw [zpow_one]; exact h.symm⟩,
    ⟨(2 : ℕ), by rw [zpow_natCast]; exact h.symm⟩, ⟨(3 : ℕ), by rw [zpow_natCast]; exact h.symm⟩,
    ⟨(4 : ℕ), by rw [zpow_natCast]; exact h.symm⟩, ⟨(5 : ℕ), by rw [zpow_natCast]; exact h.symm⟩]

private lemma m2RotPerm_sameCycle (d₁ d₂ : M2Graph.Dart) (hfst : d₁.fst = d₂.fst) :
    m2RotPerm.SameCycle d₁ d₂ :=
  (m2RotPerm_sameCycle_rep d₁).symm.trans (hfst ▸ m2RotPerm_sameCycle_rep d₂)

private def m2FaceRep (f : Fin 12) : M2Graph.Dart :=
  match f.val with
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(1, 0), by decide⟩ | 2 => ⟨(0, 2), by decide⟩
  | 3 => ⟨(4, 2), by decide⟩ | 4 => ⟨(6, 2), by decide⟩ | 5 => ⟨(5, 2), by decide⟩
  | 6 => ⟨(0, 4), by decide⟩ | 7 => ⟨(5, 1), by decide⟩ | 8 => ⟨(0, 6), by decide⟩
  | 9 => ⟨(6, 1), by decide⟩ | 10 => ⟨(0, 7), by decide⟩ | _ => ⟨(7, 1), by decide⟩

/-- Combinatorial planar map structure on `M2Graph` with `12` triangular faces. -/
def m2PlanarMap : PlanarMap M2Graph where
  rot := m2RotPerm
  rot_fst _ := rfl
  sameCycle_of_fst_eq := m2RotPerm_sameCycle
  euler_eq_two := by
    have hcard : Fintype.card M2Graph.Dart = 36 := by decide
    have hD : Nat.card M2Graph.Dart = 36 := by rw [Nat.card_eq_fintype_card, hcard]
    have hE : TauCeti.orbitCount M2Graph.dartSymmPerm = 18 := by
      have hpm := (M2Graph.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
      rw [hD] at hpm; omega
    have hV : TauCeti.orbitCount m2RotPerm = 8 := by
      have hz : ∀ (m : ℤ) (d : M2Graph.Dart), ((m2RotPerm ^ m) d).fst = d.fst := fun m ↦
        Int.induction_on m (fun _ ↦ rfl)
          (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih]; rfl)
          (fun n ih d ↦ by
            rw [zpow_sub_one, Perm.mul_apply, ih]; change (m2RotPerm⁻¹ d).fst = d.fst; rfl)
      let φV : Quotient (SameCycle.setoid m2RotPerm) → Fin 8 :=
        Quotient.lift (fun d : M2Graph.Dart ↦ d.fst) fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hz]
      have hinj : Function.Injective φV := fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        exact Quotient.sound (m2RotPerm_sameCycle a b h)
      have hsurj : Function.Surjective φV := fun u ↦ ⟨Quotient.mk _ (m2VertRep u), m2VertRep_fst u⟩
      rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φV ⟨hinj, hsurj⟩), Nat.card_fin]
    have hF : TauCeti.orbitCount (M2Graph.dartSymmPerm * m2RotPerm) = 12 := by
      rw [TauCeti.orbitCount_mul_comm]
      let fp := m2RotPerm * M2Graph.dartSymmPerm
      have hid_step : ∀ d : M2Graph.Dart,
          m2FaceId (fp d).fst (fp d).snd = m2FaceId d.fst d.snd := by decide
      have hid_inv : ∀ d : M2Graph.Dart,
          m2FaceId (fp⁻¹ d).fst (fp⁻¹ d).snd = m2FaceId d.fst d.snd := fun d ↦ by
        have h := hid_step (fp⁻¹ d); simpa [fp] using h.symm
      have hid_zpow : ∀ (m : ℤ) (d : M2Graph.Dart),
          m2FaceId ((fp ^ m) d).fst ((fp ^ m) d).snd = m2FaceId d.fst d.snd := fun m ↦
        Int.induction_on m (fun _ ↦ rfl)
          (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hid_step])
          (fun n ih d ↦ by rw [zpow_sub_one, Perm.mul_apply, ih, hid_inv])
      let φF : Quotient (SameCycle.setoid fp) → Fin 12 :=
        Quotient.lift (fun d : M2Graph.Dart ↦ m2FaceId d.fst d.snd)
          fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hid_zpow]
      have hd_rep : ∀ d : M2Graph.Dart, let r := m2FaceRep (m2FaceId d.fst d.snd)
          d = r ∨ d = fp r ∨ d = (fp ^ 2) r := by decide
      have hfp3 : ∀ f : Fin 12, (fp ^ 3) (m2FaceRep f) = m2FaceRep f := fun f ↦ by
        fin_cases f <;> rfl
      have hcyc3 : ∀ a b : M2Graph.Dart, m2FaceId a.fst a.snd = m2FaceId b.fst b.snd →
          b = a ∨ b = fp a ∨ b = (fp ^ 2) a := fun a b hid ↦ by
        have ha := hd_rep a; have hb := hd_rep b
        dsimp only at ha hb; rw [← hid] at hb
        have hr3 := hfp3 (m2FaceId a.fst a.snd)
        generalize m2FaceId a.fst a.snd = f at ha hb hr3
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply] at ha hb hr3 ⊢
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> (
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
                | exact Or.inr (Or.inl hr3.symm) | exact Or.inr (Or.inr hr3.symm)
                | exact Or.inr (Or.inr (congrArg fp hr3.symm)))
      have hinj : Function.Injective φF := fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        apply Quotient.sound
        rcases hcyc3 a b h with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, by rw [zpow_one]⟩, ⟨(2 : ℕ), by rw [zpow_natCast]⟩]
      have hsurj : Function.Surjective φF := fun f ↦
        ⟨Quotient.mk _ (m2FaceRep f), by fin_cases f <;> rfl⟩
      rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φF ⟨hinj, hsurj⟩), Nat.card_fin]
    rw [hV, hE, hF, hD]; rfl

/-- `m2PlanarMap` is a maximal planar graph (`IsMPG`). -/
theorem isMPG_m2PlanarMap : IsMPG m2PlanarMap := by
  have hcard : 3 ≤ Nat.card (Fin 8) := by rw [Nat.card_fin]; decide
  have h2 : M2Graph.IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    refine ⟨by decide, fun w ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; let r₀ : ({(0 : Fin 8)}ᶜ : Set (Fin 8)) := ⟨1, by decide⟩
      have h1 : ∀ x : ({(0 : Fin 8)}ᶜ : Set (Fin 8)),
          (M2Graph.induce ({(0 : Fin 8)}ᶜ : Set (Fin 8))).Reachable r₀ x := by
        rintro ⟨x, hx⟩
        by_cases hx1 : x = 1
        · subst hx1; exact .refl _
        · by_cases hx4 : x = 4
          · subst hx4
            exact (SimpleGraph.Adj.reachable
              (show (M2Graph.induce ({(0 : Fin 8)}ᶜ : Set (Fin 8))).Adj r₀ ⟨2, by decide⟩ from
                show M2Graph.Adj 1 2 by decide)).trans
              (SimpleGraph.Adj.reachable (show M2Graph.Adj 2 4 by decide))
          · have hx0 : x ≠ 0 := hx
            exact SimpleGraph.Adj.reachable (show M2Graph.Adj 1 x by
              clear hx; fin_cases x <;>
                first | exact absurd rfl hx0 | exact absurd rfl hx1 | exact absurd rfl hx4 | decide)
      exact (connected_iff _).mpr ⟨fun x y ↦ (h1 x).symm.trans (h1 y), ⟨r₀⟩⟩
    · let r₀ : ({w}ᶜ : Set (Fin 8)) := ⟨0, Ne.symm hw0⟩
      have h0 : ∀ x : ({w}ᶜ : Set (Fin 8)),
          (M2Graph.induce ({w}ᶜ : Set (Fin 8))).Reachable r₀ x := by
        rintro ⟨x, hx⟩
        by_cases hx0 : x = 0
        · subst hx0; exact .refl _
        · by_cases hx5 : x = 5
          · subst hx5; by_cases hw1 : w = 1
            · exact (SimpleGraph.Adj.reachable (show (M2Graph.induce ({w}ᶜ : Set (Fin 8))).Adj r₀
                  ⟨2, by intro h; exact absurd h (by subst hw1; decide)⟩ from
                show M2Graph.Adj 0 2 by decide)).trans
                (SimpleGraph.Adj.reachable (show M2Graph.Adj 2 5 by decide))
            · exact (SimpleGraph.Adj.reachable (show (M2Graph.induce ({w}ᶜ : Set (Fin 8))).Adj r₀
                  ⟨1, Ne.symm hw1⟩ from show M2Graph.Adj 0 1 by decide)).trans
                (SimpleGraph.Adj.reachable (show M2Graph.Adj 1 5 by decide))
          · have hadj : M2Graph.Adj 0 x := by
              clear hx; fin_cases x <;> first | exact absurd rfl hx0 | exact absurd rfl hx5 | decide
            exact SimpleGraph.Adj.reachable hadj
      exact (connected_iff _).mpr ⟨fun x y ↦ (h0 x).symm.trans (h0 y), ⟨r₀⟩⟩
  have hpow3 : ∀ d : M2Graph.Dart, (m2PlanarMap.facePerm ^ 3) d = d := by decide
  refine ⟨hcard, h2, fun d ↦ ?_⟩
  have hge3 := three_le_minimalPeriod_facePerm h2 m2PlanarMap d
  have hp3 : Function.IsPeriodicPt m2PlanarMap.facePerm 3 d := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hpow3 d
  have hle3 := hp3.minimalPeriod_le (by decide)
  omega

/-- `M2Graph` is `4`-colorable (`RGB2_nolineno.tex:845`, `EP_e_diamond_TypeA4.pdf`, coloring edge
`01` red: `{0, 5} ↦ 0`, `{1, 4} ↦ 1`, `{2, 7} ↦ 2`, `{3, 6} ↦ 3`). -/
theorem colorable_four_m2Graph : M2Graph.Colorable 4 := by
  let f : Fin 8 → Fin 4
    | 0 | 5 => 0 | 1 | 4 => 1 | 2 | 7 => 2 | 3 | 6 => 3
  refine ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
  revert hxy; fin_cases x <;> fin_cases y <;> decide

/-- Selected edge `e = (0 → 1)` of `M2Graph` (`a = 0, b = 1, N = 2, S = 3`). -/
def m2Dart : M2Graph.Dart := ⟨(0, 1), by decide⟩

private def m2TypeAColorFun : Fin 8 → Fin 4
  | 0 | 1 => kleinColor1
  | 2 | 3 => kleinColor2
  | 4 | 5 | 7 => kleinColor4
  | 6 => kleinColor3

private lemma m2_del_adj {x y : Fin 8} (h1 : M2Graph.Adj x y) (h2 : s(x, y) ≠ s((0 : Fin 8), 1)) :
    (M2Graph.deleteEdges {s(m2Dart.fst, m2Dart.snd)}).Adj x y :=
  deleteEdges_adj.mpr ⟨h1, Set.mem_singleton_iff.not.mpr h2⟩

/-- Explicit Type A `RGBTiling` on `Q₂ = M₂ - {01}` (`EP_e_diamond_TypeA3.pdf`) with all four
outer edges colored `.blue`. -/
noncomputable def m2TypeABlueTiling :
    RGBTiling (mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart)
      (deleteEdgeOuterDart isMPG_m2PlanarMap m2Dart) :=
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
  hsemi.rgbTilingOfColoringFour <| Coloring.mk m2TypeAColorFun fun {x y} hxy ↦ by
    obtain ⟨hk12, hk13, hk14, hk23, hk24, hk34⟩ := kleinColor_pairwise_ne
    obtain ⟨hadj, hne01⟩ := deleteEdges_adj.mp hxy
    have hne01' : s(x, y) ≠ s((0 : Fin 8), 1) := Set.mem_singleton_iff.not.mp hne01
    revert hadj hne01'; fin_cases x <;> fin_cases y <;>
      first
      | exact fun h _ ↦ absurd h (by decide)
      | exact fun _ h ↦ absurd rfl h
      | exact fun _ h ↦ absurd Sym2.eq_swap h
      | (intro _ _; simp only [m2TypeAColorFun, ne_eq, hk12, hk12.symm, hk13, hk13.symm,
          hk14, hk14.symm, hk23, hk23.symm, hk24, hk24.symm, hk34, hk34.symm, not_false_eq_true])

private lemma m2TypeABlueTiling_isBT4b :
    let Q₂ := mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
    let d_out₂ := deleteEdgeOuterDart isMPG_m2PlanarMap m2Dart
    IsBT4b Q₂ d_out₂ (m2TypeABlueTiling.colorSet .blue) := by
  intro Q₂ d_out₂
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
  obtain ⟨he0, he1, he2, he3⟩ :=
    outerEdges_mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
  have hN : (m2PlanarMap.facePerm m2Dart).snd = 2 := by decide
  have hS : (m2PlanarMap.facePerm m2Dart.symm).snd = 3 := by decide
  rw [hS] at he0 he1; rw [hN] at he2 he3
  have h0sub : ∀ z : ZMod 2 × ZMod 2, 0 - z = z := by decide
  have hblue : ∀ {x y : Fin 8}, (M2Graph.deleteEdges {s(m2Dart.fst, m2Dart.snd)}).Adj x y →
      m2TypeAColorFun x = kleinColor1 ∧ m2TypeAColorFun y = kleinColor2 ∨
      m2TypeAColorFun x = kleinColor2 ∧ m2TypeAColorFun y = kleinColor1 →
      m2TypeABlueTiling.color s(x, y) = .blue := fun {x y} hxy hpat ↦
    EdgeColor.toKlein_injective <| by
      dsimp only [m2TypeABlueTiling]
      rw [IsSemiMPG.rgbTilingOfColoringFour_toKlein _ _ hxy]
      rcases hpat with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        change fin4EquivKlein (m2TypeAColorFun y) - fin4EquivKlein (m2TypeAColorFun x) = _
      · rw [hx, hy, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, sub_zero]
      · rw [hx, hy, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, h0sub]
  refine ⟨hsemi.isRTilingStar_colorSet m2TypeABlueTiling .blue, ?_, ?_, ?_, ?_⟩
  · exact (m2TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₂ d_out₂ _, by
      rw [he0]; exact hblue (m2_del_adj (by decide) (by decide)) (Or.inl ⟨rfl, rfl⟩)⟩
  · exact (m2TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₂ d_out₂ _, by
      rw [he1]; exact hblue (m2_del_adj (by decide) (by decide)) (Or.inr ⟨rfl, rfl⟩)⟩
  · exact (m2TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₂ d_out₂ _, by
      rw [he2]; exact hblue (m2_del_adj (by decide) (by decide)) (Or.inl ⟨rfl, rfl⟩)⟩
  · exact (m2TypeABlueTiling.mem_colorSet .blue _).mpr ⟨outerEdge_mem_edgeSet Q₂ d_out₂ _, by
      rw [he3]; exact hblue (m2_del_adj (by decide) (by decide)) (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Uniqueness of `\mathcal{BT}_{4b}(M₂ - {e})` (`|\mathcal{BT}_{4b}(Q₂)| = 1`,
`RGB2_nolineno.tex:845`)**: the only all-blue boundary `R`-tiling without odd cycles on
`Q₂ = M₂ - {01}` is `{{0, 2}, {1, 2}, {0, 3}, {1, 3}, {4, 6}, {5, 6}, {6, 7}}`. -/
theorem m2_bt4b_eq_singleton :
    let Q₂ := mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
    let d_out₂ := deleteEdgeOuterDart isMPG_m2PlanarMap m2Dart
    {T_b : Set (Sym2 (Fin 8)) | IsBT4b Q₂ d_out₂ T_b} =
      {({s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(4, 6), s(5, 6), s(6, 7)} : Set (Sym2 (Fin 8)))} := by
  intro Q₂ d_out₂
  let H := M2Graph.deleteEdges {s(m2Dart.fst, m2Dart.snd)}
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
  obtain ⟨he0, he1, he2, he3⟩ :=
    outerEdges_mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
  have hN : (m2PlanarMap.facePerm m2Dart).snd = 2 := by decide
  have hS : (m2PlanarMap.facePerm m2Dart.symm).snd = 3 := by decide
  rw [hS] at he0 he1; rw [hN] at he2 he3
  have huniq : ∀ T_b : Set (Sym2 (Fin 8)), IsBT4b Q₂ d_out₂ T_b →
      T_b = {s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(4, 6), s(5, 6), s(6, 7)} := by
    rintro T_b ⟨hrts, hm0, hm1, hm2, hm3⟩
    obtain ⟨hrt, hbip⟩ := (isRTilingStar_iff Q₂ d_out₂ T_b).mp hrts
    rw [he0, show s(m2Dart.toProd.1, (3 : Fin 8)) = s(0, 3) from rfl] at hm0
    rw [he1, show s((3 : Fin 8), m2Dart.toProd.2) = s(3, 1) from rfl] at hm1
    rw [he2, show s(m2Dart.toProd.2, (2 : Fin 8)) = s(1, 2) from rfl] at hm2
    rw [he3, show s((2 : Fin 8), m2Dart.toProd.1) = s(2, 0) from rfl] at hm3
    obtain ⟨hsub, g, hg⟩ := (isGrandRTiling_iff H T_b).mp (hsemi.isGrandRTiling hrt)
    have hg3 : g 3 = g 0 := ((hg (m2_del_adj (by decide) (by decide))).mp hm0).symm
    have hg1 : g 1 = g 0 := ((hg (m2_del_adj (by decide) (by decide))).mp hm1).symm.trans hg3
    have hg2 : g 2 = g 0 := ((hg (m2_del_adj (by decide) (by decide))).mp hm2).symm.trans hg1
    have hno3 : ∀ {u v w : Fin 8}, H.Adj u v → H.Adj v w →
        s(w, u) ∈ T_b → g v = g u → g v = g w → False := fun {u v w} huv hvw hwu hvu hvw_eq ↦ by
      have hm1' : (edgeSubgraph H T_b).Adj u v := edgeSubgraph_adj.mpr ⟨huv, (hg huv).mpr hvu.symm⟩
      have hm2' : (edgeSubgraph H T_b).Adj v w := edgeSubgraph_adj.mpr ⟨hvw, (hg hvw).mpr hvw_eq⟩
      have hm3' : (edgeSubgraph H T_b).Adj w u :=
        edgeSubgraph_adj.mpr ⟨(hsub hwu : H.Adj w u), hwu⟩
      have hev := even_length_of_colorable_two hbip (.cons hm1' (.cons hm2' (.cons hm3' .nil)))
      rw [Walk.length_cons, Walk.length_cons, Walk.length_cons, Walk.length_nil] at hev
      exact absurd hev (by decide)
    have hg4_ne : g 4 ≠ g 0 := fun h ↦ hno3 (m2_del_adj (by decide) (by decide) : H.Adj 0 4)
      (m2_del_adj (by decide) (by decide) : H.Adj 4 2) hm3 h (h.trans hg2.symm)
    have hg5_ne : g 5 ≠ g 0 := fun h ↦ hno3 (m2_del_adj (by decide) (by decide) : H.Adj 2 5)
      (m2_del_adj (by decide) (by decide) : H.Adj 5 1) hm2 (h.trans hg2.symm) (h.trans hg1.symm)
    have hg6_ne : g 6 ≠ g 0 := fun h ↦ hno3 (m2_del_adj (by decide) (by decide) : H.Adj 0 6)
      (m2_del_adj (by decide) (by decide) : H.Adj 6 2) hm3 h (h.trans hg2.symm)
    have hg7_ne : g 7 ≠ g 0 := fun h ↦ hno3 (m2_del_adj (by decide) (by decide) : H.Adj 3 7)
      (m2_del_adj (by decide) (by decide) : H.Adj 7 0) hm0 (h.trans hg3.symm) h
    have hz2 : ∀ z0 z x : ZMod 2, z ≠ z0 → x ≠ z0 → x = z := by decide
    have hg_eq : ∀ i : Fin 8, g i = if (4 : Fin 8) ≤ i then g 4 else g 0 := fun i ↦ by
      fin_cases i <;>
        first
        | exact (ite_eq_right (by decide)).symm
        | exact hg1.trans (ite_eq_right (by decide)).symm
        | exact hg2.trans (ite_eq_right (by decide)).symm
        | exact hg3.trans (ite_eq_right (by decide)).symm
        | exact (ite_eq_left (by decide)).symm
        | exact (hz2 _ _ _ hg4_ne hg5_ne).trans (ite_eq_left (by decide)).symm
        | exact (hz2 _ _ _ hg4_ne hg6_ne).trans (ite_eq_left (by decide)).symm
        | exact (hz2 _ _ _ hg4_ne hg7_ne).trans (ite_eq_left (by decide)).symm
    have hiff_part : ∀ x y : Fin 8, M2Graph.Adj x y → s(x, y) ≠ s((0 : Fin 8), 1) →
        (((4 : Fin 8) ≤ x ↔ (4 : Fin 8) ≤ y) ↔
          (s(x, y) = s(0, 2) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(0, 3) ∨ s(x, y) = s(1, 3) ∨
            s(x, y) = s(4, 6) ∨ s(x, y) = s(5, 6) ∨ s(x, y) = s(6, 7))) := by decide
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hxy : H.Adj x y
    · rw [hg hxy, hg_eq x, hg_eq y]
      have hite_iff : ((if (4 : Fin 8) ≤ x then g 4 else g 0) =
          (if (4 : Fin 8) ≤ y then g 4 else g 0)) ↔ ((4 : Fin 8) ≤ x ↔ (4 : Fin 8) ≤ y) := by
        by_cases hx : (4 : Fin 8) ≤ x <;> by_cases hy : (4 : Fin 8) ≤ y <;>
          simp [hx, hy, hg4_ne, hg4_ne.symm]
      rw [hite_iff]
      obtain ⟨hM, hne01⟩ := deleteEdges_adj.mp hxy
      exact hiff_part x y hM (Set.mem_singleton_iff.not.mp hne01)
    · refine ⟨fun hm ↦ (hxy (hsub hm)).elim, fun hmem ↦ False.elim (hxy ?_)⟩
      rcases hmem with h | h | h | h | h | h | h <;>
        (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact m2_del_adj (by decide) (by decide)
  ext T_b; simp only [Set.mem_singleton_iff]
  exact ⟨huniq T_b, fun h ↦ by
    rw [h, ← huniq _ m2TypeABlueTiling_isBT4b]; exact m2TypeABlueTiling_isBT4b⟩

/-- **`M₂` Satisfies `HasTypeASyndrome` Along `m2Dart` (`RGB2_nolineno.tex:844-846`)**:
`\mathcal{BT}_{4b}(M₂ - {e})` is nonempty, and every `RGBTiling` extending its unique member has
both a `.red` simple path and a `.green` simple path of length `2` between `0` and `1` (via `6 = y`
and `7 = z`). -/
theorem hasTypeASyndrome_m2PlanarMap :
    HasTypeASyndrome isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart := by
  let Q₂ := mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
  let d_out₂ := deleteEdgeOuterDart isMPG_m2PlanarMap m2Dart
  let H := M2Graph.deleteEdges {s(m2Dart.fst, m2Dart.snd)}
  let hsemi := isSemiMPG_mpgDeleteEdge isMPG_m2PlanarMap (by rw [Nat.card_fin]; decide) m2Dart
  refine ⟨⟨m2TypeABlueTiling.colorSet .blue, m2TypeABlueTiling_isBT4b⟩, fun T_b hTb T_rgb hset ↦ ?_⟩
  have hTb_eq : T_b = {s(0, 2), s(1, 2), s(0, 3), s(1, 3), s(4, 6), s(5, 6), s(6, 7)} := by
    have hm : T_b ∈ ({S | IsBT4b Q₂ d_out₂ S} : Set (Set (Sym2 (Fin 8)))) := hTb
    rwa [m2_bt4b_eq_singleton, Set.mem_singleton_iff] at hm
  rw [← hset] at hTb_eq
  obtain ⟨φ, hφ⟩ := hsemi.exists_klein_coloring_of_rgbTiling T_rgb
  have h06 : H.Adj 0 6 := m2_del_adj (by decide) (by decide)
  have h16 : H.Adj 1 6 := m2_del_adj (by decide) (by decide)
  have h07 : H.Adj 0 7 := m2_del_adj (by decide) (by decide)
  have h17 : H.Adj 1 7 := m2_del_adj (by decide) (by decide)
  have hc_mem : ∀ e, e ∈ ({s((0 : Fin 8), 2), s(1, 2), s(0, 3), s(1, 3), s(4, 6), s(5, 6),
      s(6, 7)} : Set (Sym2 (Fin 8))) → T_rgb.color e = .blue := fun e he ↦
    ((T_rgb.mem_colorSet .blue _).mp (by rw [hTb_eq]; exact he)).2
  have hc06_nb : T_rgb.color s(0, 6) ≠ .blue := fun hb ↦ by
    have hm : s((0 : Fin 8), 6) ∈ T_rgb.colorSet .blue :=
      (T_rgb.mem_colorSet .blue _).mpr ⟨h06, hb⟩
    rw [hTb_eq] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact absurd hm (by decide)
  have hφ01 : φ 0 = φ 1 := by
    have hd0 := hφ (m2_del_adj (by decide) (by decide) : H.Adj 0 3)
    have hd1 := hφ (m2_del_adj (by decide) (by decide) : H.Adj 1 3)
    rw [hc_mem _ (by simp)] at hd0; rw [hc_mem _ (by simp)] at hd1
    rw [klein_sub_eq_add_fc] at hd0 hd1
    exact add_left_cancel (hd0.trans hd1.symm)
  have hc16 : T_rgb.color s(1, 6) = T_rgb.color s(0, 6) :=
    EdgeColor.toKlein_injective <| by rw [← hφ h16, ← hφ h06, hφ01]
  have hc17 : T_rgb.color s(1, 7) = T_rgb.color s(0, 7) :=
    EdgeColor.toKlein_injective <| by rw [← hφ h17, ← hφ h07, hφ01]
  have hklein_mid : ∀ x y z : ZMod 2 × ZMod 2, z + x = y + x + (z + y) := by decide
  have hc07 : T_rgb.color s(0, 7) = EdgeColor.blue.swapOther (T_rgb.color s(0, 6)) :=
    EdgeColor.toKlein_injective <| by
      rw [EdgeColor.swapOther_toKlein hc06_nb, ← hφ h07, ← hφ h06,
        ← hc_mem s(6, 7) (by simp), ← hφ (m2_del_adj (by decide) (by decide) : H.Adj 6 7),
        klein_sub_eq_add_fc, klein_sub_eq_add_fc, klein_sub_eq_add_fc]
      exact hklein_mid (φ 0) (φ 6) (φ 7)
  have hpath2 : ∀ (w : Fin 8) (c : EdgeColor), w ≠ 0 → w ≠ 1 →
      H.Adj 0 w → H.Adj 1 w → T_rgb.color s(0, w) = c → T_rgb.color s(1, w) = c →
      ∃ P : (T_rgb.colorGraph c).Walk m2Dart.fst m2Dart.snd,
        P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := fun w c hw0 hw1 h0w h1w hc0w hc1w ↦ by
    let P : (T_rgb.colorGraph c).Walk 0 1 :=
      .cons ((T_rgb.colorGraph_adj c 0 w).mpr ⟨h0w, hc0w⟩)
        (.cons ((T_rgb.colorGraph_adj c w 1).mpr
          ⟨h1w.symm, by simpa [Sym2.eq_swap] using hc1w⟩) .nil)
    have hnd : P.support.Nodup := by
      rw [Walk.support_cons, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.nodup_cons]
      exact ⟨by rw [List.mem_cons, List.mem_singleton, not_or]; exact ⟨hw0.symm, by decide⟩,
        by rw [List.mem_singleton]; exact hw1, List.nodup_singleton _⟩
    exact ⟨P, Walk.isPath_def P |>.mpr hnd, ⟨1, rfl⟩, le_rfl⟩
  rcases hcol6 : T_rgb.color s(0, 6) with _ | _ | _
  · have hc07' : T_rgb.color s(0, 7) = .green := by
      rw [hc07, hcol6]; exact EdgeColor.swapOther_eq_of_ne (by decide) (by decide) (by decide)
    exact ⟨hpath2 6 .red (by decide) (by decide) h06 h16 hcol6 (hc16.trans hcol6),
      hpath2 7 .green (by decide) (by decide) h07 h17 hc07' (hc17.trans hc07')⟩
  · have hc07' : T_rgb.color s(0, 7) = .red := by
      rw [hc07, hcol6]; exact EdgeColor.swapOther_eq_of_ne (by decide) (by decide) (by decide)
    exact ⟨hpath2 7 .red (by decide) (by decide) h07 h17 hc07' (hc17.trans hc07'),
      hpath2 6 .green (by decide) (by decide) h06 h16 hcol6 (hc16.trans hcol6)⟩
  · exact (hc06_nb hcol6).elim

end CounterexampleM2

end Papers.arxiv_2309_09999
