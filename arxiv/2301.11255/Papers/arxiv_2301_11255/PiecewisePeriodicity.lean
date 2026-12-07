module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs

import Papers.arxiv_2301_11255.BrotherTiles
import Papers.arxiv_2301_11255.NiceCorollary
import Papers.arxiv_2301_11255.PeriodicDecomp
import Papers.arxiv_2301_11255.PolynomialWeyl
import Papers.arxiv_2301_11255.PropertyStar
import Papers.arxiv_2301_11255.SFT
import Papers.arxiv_2301_11255.WeylAction

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.Topology.Order.Bornology

/-!
# Lifting Piecewise $(d - 1)$-Periodic Joint Co-Tiles to $d$-Periodicity

Formalizes Section 6 (Lemma 6.2 and Theorem 1.3), Corollaries 1.7 and 1.10, and Section 8.1
(Proposition 8.1 and the integer-valued co-tile example $F = \{0, 1, 3, 4, 6, 7\} \Subset
\mathbb{Z}$) of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint
co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis 2024:13) under standard Lean
axioms.

## Main declarations

- **Section 6 (Lemma 6.2 & Theorem 1.3)**: `pred_to_d_periodic_functions_fg`,
  `pred_to_d_periodic_functions`, `from_piecewise_periodic_to_periodic_fg`,
  `from_piecewise_periodic_to_periodic`.
- **Section 8.1 (Proposition 8.1 & example)**:
  `from_piecewise_periodic_intCoTile_to_periodic_fg`,
  `from_piecewise_periodic_intCoTile_to_periodic`, `sec81ExampleTile`, `sec81IntCoTile`,
  `not_tiles_sec81ExampleTile`, `isIntCoTile_sec81ExampleTile`.
- **Corollaries 1.7 & 1.10**: `property_star_admits_periodic_jointCoTile`,
  `tilesPeriodically_iff_exists_property_star`,
  `tilesPeriodically_z3_iff_exists_property_star`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- Section 1 (Theorem 1.3, `main.tex:261-274`; Corollary 1.7, `main.tex:319-321`;
  Corollary 1.10, `main.tex:344-347`);
- Section 6 (Lemma 6.2, `main.tex:1150-1158`, and proof of Theorem 1.3, `main.tex:1164-1184`);
- Section 8.1 (Proposition 8.1 and $F = \{0, 1, 3, 4, 6, 7\} \Subset \mathbb{Z}$,
  `main.tex:1321-1346`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open SymbolicDynamics.FullShift
open scoped Pointwise Cardinal

/-! ### 1. Lifting piecewise `(d - 1)`-periodic functions and joint co-tiles -/

section LiftingToPeriodic

private theorem rank_addSubgroupOf_eq_rank_inf {G : Type*} [AddCommGroup G]
    (H Γ : AddSubgroup G) :
    Module.rank ℤ (H.addSubgroupOf Γ) = Module.rank ℤ (H ⊓ Γ : AddSubgroup G) :=
  ({ toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (H.addSubgroupOf Γ).toIntSubmodule ≃ₗ[ℤ] (H ⊓ Γ : AddSubgroup G).toIntSubmodule).rank_eq

private theorem finiteIndex_funcStabilizer_one {G : Type*} [AddCommGroup G] :
    (funcStabilizer (1 : G → ℝ)).FiniteIndex := by
  rw [show funcStabilizer (1 : G → ℝ) = ⊤ by ext v; simp]; infer_instance

private theorem isBounded_range_finset_sum_int {Γ ι : Type*} (s : Finset ι) {f : ι → Γ → ℤ}
    (hf : ∀ i ∈ s, Bornology.IsBounded (Set.range (f i))) :
    Bornology.IsBounded (Set.range fun x : Γ ↦ ∑ i ∈ s, f i x) := by
  classical
  choose L hL using fun i : s ↦ (hf i.1 i.2).bddBelow
  choose U hU using fun i : s ↦ (hf i.1 i.2).bddAbove
  refine (Metric.isBounded_Icc (∑ i : s, L i) (∑ i : s, U i)).subset ?_
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_Icc]; rw [← Finset.sum_attach s (fun i ↦ f i x)]
  exact ⟨Finset.sum_le_sum fun i _ ↦ hL i ⟨x, rfl⟩, Finset.sum_le_sum fun i _ ↦ hU i ⟨x, rfl⟩⟩

private theorem finiteIndex_map_subtype_of_finiteIndex {G : Type*} [AddCommGroup G]
    {Γ : AddSubgroup G} (hΓ : Γ.FiniteIndex) {K : AddSubgroup Γ} (hK : K.FiniteIndex) :
    (K.map Γ.subtype).FiniteIndex := by
  classical
  have _ : Finite (G ⧸ Γ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ
  have _ : Finite (Γ ⧸ K) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hK
  let Φ : (Γ ⧸ K) × (G ⧸ Γ) → G ⧸ K.map Γ.subtype :=
    fun p ↦ QuotientAddGroup.mk ((Quotient.out p.1).1 + Quotient.out p.2)
  refine AddSubgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective Φ fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let q₂ : G ⧸ Γ := QuotientAddGroup.mk x
  let γ : Γ := ⟨x - Quotient.out q₂, QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq q₂).symm⟩
  let q₁ : Γ ⧸ K := QuotientAddGroup.mk γ
  refine ⟨(q₁, q₂), QuotientAddGroup.eq_iff_sub_mem.mpr
    ⟨Quotient.out q₁ - γ, QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq q₁), ?_⟩⟩
  change (Quotient.out q₁).1 - (x - Quotient.out q₂) = (Quotient.out q₁).1 + Quotient.out q₂ - x
  abel

private theorem isKPeriodicFunc_intCast {G : Type*} [AddCommGroup G] {k : ℕ} {f : G → ℤ}
    (hf : IsKPeriodicFunc k f) : IsKPeriodicFunc k (fun x ↦ (f x : ℝ)) := by
  have heq : funcStabilizer f = funcStabilizer (fun x ↦ (f x : ℝ)) := by
    ext v; simp only [mem_funcStabilizer_iff]
    exact forall_congr' fun x ↦ ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [isKPeriodicFunc_iff, ← heq]; exact isKPeriodicFunc_iff.mp hf

/-- On any finitely generated abelian group `G` of `ℤ`-rank `d`, if `f : G → ℝ` takes values in a
finite set `Sigma`, is `(d - 1)`-periodic, and every convolution `g j * f` with finitely supported
`g j : G → ℝ` has finite-index stabilizer, then there exists a `d`-periodic `f_tilde : G → ℝ`
taking values in `Sigma` with `(funcStabilizer f_tilde).FiniteIndex` and
`g j * f_tilde = g j * f` for all `j`. -/
theorem pred_to_d_periodic_functions_fg {G : Type*} [AddCommGroup G] [AddGroup.FG G] {d r : ℕ}
    (hG : Module.rank ℤ G = (d : Cardinal)) (Sigma : Finset ℝ) (g : Fin r → G → ℝ)
    (hg_supp : ∀ j : Fin r, (Function.support (g j)).Finite) {f : G → ℝ}
    (hf_mem : ∀ x : G, f x ∈ Sigma) (hf_per : IsKPeriodicFunc (d - 1) f)
    (hconv_fi : ∀ j : Fin r, (funcStabilizer (finitelySupportedConv (g j) f)).FiniteIndex) :
    ∃ f_tilde : G → ℝ,
      (∀ x : G, f_tilde x ∈ Sigma) ∧
      IsKPeriodicFunc d f_tilde ∧
      (funcStabilizer f_tilde).FiniteIndex ∧
      ∀ j : Fin r, finitelySupportedConv (g j) f_tilde = finitelySupportedConv (g j) f := by
  classical
  let Γ : AddSubgroup G := ⨅ j : Fin r, funcStabilizer (finitelySupportedConv (g j) f)
  have hΓ_fi : Γ.FiniteIndex := AddSubgroup.finiteIndex_iInf hconv_fi
  have _ : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have _ : AddGroup.FG Γ :=
    Module.Finite.iff_addGroup_fg.mp (show Module.Finite ℤ Γ.toIntSubmodule from inferInstance)
  have hΓ_rank : Module.rank ℤ Γ = (d : Cardinal) :=
    (finiteIndex_iff_rank_eq_of_fg hG Γ).mp hΓ_fi
  have _ : Finite (G ⧸ Γ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ_fi
  let Q := G ⧸ Γ; let _ : Fintype Q := Fintype.ofFinite Q
  let mkQ : G →+ Q := QuotientAddGroup.mk' Γ
  let rep : Q → G := Quotient.out
  let γOf : G → Γ := fun x ↦ ⟨x - rep (mkQ x),
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (mkQ x)).symm⟩
  have hγOf_add : ∀ (γ : Γ) (x : G), mkQ (γ.1 + x) = mkQ x ∧ γOf (γ.1 + x) = γ + γOf x :=
    fun γ x ↦ by
      have hmk : mkQ (γ.1 + x) = mkQ x := by
        rw [map_add, show mkQ γ.1 = 0 from (QuotientAddGroup.eq_zero_iff γ.1).mpr γ.2, zero_add]
      refine ⟨hmk, Subtype.ext ?_⟩
      change (γ.1 + x) - rep (mkQ (γ.1 + x)) = γ.1 + (x - rep (mkQ x)); rw [hmk]; abel
  let A := Q → {c : ℝ // c ∈ Sigma}
  have _ : Inhabited {c : ℝ // c ∈ Sigma} := ⟨⟨f 0, hf_mem 0⟩⟩
  have _ : Inhabited A := inferInstance; have _ : Finite A := inferInstance
  have _ : DiscreteTopology A := inferInstance
  let extX : (Γ → A) → (G → ℝ) := fun y x ↦ (y (γOf x) (mkQ x)).1
  let y_f : Γ → A := fun γ q ↦ ⟨f (γ.1 + rep q), hf_mem _⟩
  have hext_yf : extX y_f = f := funext fun x ↦ congrArg f (sub_add_cancel x (rep (mkQ x)))
  let S : Fin r → Finset G := fun j ↦ (hg_supp j).toFinset
  have hS_supp : ∀ j : Fin r, Function.support (g j) ⊆ (S j : Set G) := fun j x hx ↦
    Finset.mem_coe.mpr ((hg_supp j).mem_toFinset.mpr hx)
  let W : Finset Γ := Finset.univ.biUnion fun j : Fin r ↦
    Finset.univ.biUnion fun q : Q ↦ (S j).image fun s ↦ γOf (rep q - s)
  have hmem_W : ∀ (j : Fin r) (q : Q) {s : G}, s ∈ S j → γOf (rep q - s) ∈ W := fun j q {s} hs ↦
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_univ _, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩⟩
  let 𝓕 : Set (W → A) :=
    {P : W → A | ∃ (j : Fin r) (q : Q),
      (∑ s ∈ (S j).attach,
        g j s.1 * (P ⟨γOf (rep q - s.1), hmem_W j q s.2⟩ (mkQ (rep q - s.1))).1) ≠
      finitelySupportedConv (g j) f (rep q)}
  let X : Subshift A Γ := ofWindowForbidden W 𝓕
  have hmem_X : ∀ y : Γ → A,
      y ∈ X ↔ ∀ j : Fin r, finitelySupportedConv (g j) (extX y) = finitelySupportedConv (g j) f :=
    fun y ↦ by
      rw [mem_ofWindowForbidden_iff]
      simp only [𝓕, Set.mem_ofPred_eq, not_exists, not_ne_iff, shift_apply]
      have heval : ∀ (γ : Γ) (j : Fin r) (q : Q),
          (∑ s ∈ (S j).attach,
            g j s.1 * (y (γ + γOf (rep q - s.1)) (mkQ (rep q - s.1))).1) =
          finitelySupportedConv (g j) (extX y) (γ.1 + rep q) := fun γ j q ↦ by
        rw [finitelySupportedConv_eq_sum_of_support_subset (hS_supp j),
          ← Finset.sum_attach (S j) (fun s ↦ g j s * extX y (γ.1 + rep q - s))]
        refine Finset.sum_congr rfl fun s _ ↦ congrArg (g j s.1 * ·) ?_
        obtain ⟨hmk, hγ⟩ := hγOf_add γ (rep q - s.1)
        rw [show γ.1 + rep q - s.1 = γ.1 + (rep q - s.1) by abel]; simp only [extX, hmk, hγ]
      have hconv_inv : ∀ (γ : Γ) (j : Fin r) (q : Q),
          finitelySupportedConv (g j) f (γ.1 + rep q) = finitelySupportedConv (g j) f (rep q) :=
        fun γ j q ↦ by
          rw [add_comm]; exact mem_funcStabilizer_iff.mp (AddSubgroup.mem_iInf.mp γ.2 j) (rep q)
      refine ⟨fun h j ↦ funext fun x ↦ ?_, fun h γ j q ↦ by rw [heval, h j, hconv_inv]⟩
      rw [show x = (γOf x).1 + rep (mkQ x) by dsimp only [γOf]; abel,
        ← heval (γOf x) j (mkQ x), hconv_inv (γOf x) j (mkQ x)]
      exact h (γOf x) j (mkQ x)
  have hyf_per : IsKPeriodicFunc (d - 1) y_f := by
    let K : AddSubgroup Γ := (funcStabilizer f).addSubgroupOf Γ
    have hK_le : K ≤ funcStabilizer y_f := fun γ hγ ↦ mem_funcStabilizer_iff.mpr fun δ ↦ by
      ext q; change f ((δ.1 + γ.1) + rep q) = f (δ.1 + rep q)
      rw [show (δ.1 + γ.1) + rep q = (δ.1 + rep q) + γ.1 by abel]
      exact mem_funcStabilizer_iff.mp hγ (δ.1 + rep q)
    refine isKPeriodicFunc_iff_exists_subgroup.mpr ⟨K, ?_, hK_le⟩
    rw [rank_addSubgroupOf_eq_rank_inf, rank_inf_finiteIndex (funcStabilizer f) hΓ_fi]
    exact isKPeriodicFunc_iff.mp hf_per
  obtain ⟨y_tilde, hy_tilde_X, _, hy_tilde_fi⟩ := exists_isKPeriodicFunc_of_pred hΓ_rank
    (isOfFiniteType_iff_exists_ofWindowForbidden.mpr ⟨W, 𝓕, rfl⟩)
    ⟨y_f, (hmem_X y_f).mpr fun j ↦ by rw [hext_yf], hyf_per⟩
  let f_tilde : G → ℝ := extX y_tilde
  have hstab_le : (funcStabilizer y_tilde).map Γ.subtype ≤ funcStabilizer f_tilde := by
    rintro _ ⟨γ, hγ, rfl⟩; refine mem_funcStabilizer_iff.mpr fun x ↦ ?_
    change f_tilde (x + γ.1) = f_tilde x; rw [add_comm x γ.1]
    obtain ⟨hmk, hγ_eq⟩ := hγOf_add γ x
    simp only [f_tilde, extX, hmk, hγ_eq, add_comm γ (γOf x)]
    exact congrArg (fun a : A ↦ (a (mkQ x)).1) (mem_funcStabilizer_iff.mp hγ (γOf x))
  have _ := finiteIndex_map_subtype_of_finiteIndex hΓ_fi hy_tilde_fi
  have hft_fi : (funcStabilizer f_tilde).FiniteIndex := AddSubgroup.finiteIndex_of_le hstab_le
  exact ⟨f_tilde, fun x ↦ (y_tilde (γOf x) (mkQ x)).2,
    isKPeriodicFunc_iff.mpr ((finiteIndex_iff_le_rank_of_fg hG _).mp hft_fi),
    hft_fi, (hmem_X y_tilde).mp hy_tilde_X⟩

/-- On `ℤ^d`, if `f : (Fin d → ℤ) → ℝ` takes values in a finite set `Sigma`, is `(d - 1)`-periodic,
and every convolution `g j * f` with finitely supported `g j` has finite-index stabilizer, then
there exists a `d`-periodic `f_tilde` taking values in `Sigma` with finite-index stabilizer and
matching convolutions `g j * f_tilde = g j * f`. -/
theorem pred_to_d_periodic_functions {d r : ℕ} (Sigma : Finset ℝ) (g : Fin r → (Fin d → ℤ) → ℝ)
    (hg_supp : ∀ j : Fin r, (Function.support (g j)).Finite) {f : (Fin d → ℤ) → ℝ}
    (hf_mem : ∀ x, f x ∈ Sigma) (hf_per : IsKPeriodicFunc (d - 1) f)
    (hconv_fi : ∀ j : Fin r, (funcStabilizer (finitelySupportedConv (g j) f)).FiniteIndex) :
    ∃ f_tilde : (Fin d → ℤ) → ℝ,
      (∀ x, f_tilde x ∈ Sigma) ∧
      IsKPeriodicFunc d f_tilde ∧
      (funcStabilizer f_tilde).FiniteIndex ∧
      ∀ j : Fin r, finitelySupportedConv (g j) f_tilde = finitelySupportedConv (g j) f :=
  pred_to_d_periodic_functions_fg (rank_int_pi_fin d) Sigma g hg_supp hf_mem hf_per hconv_fi

private theorem lift_merged_pred_periodic_family {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {d k m' : ℕ} (hG : Module.rank ℤ G = (d : Cardinal)) (F : Fin k → Finset G)
    {hR : Fin m' → G → ℝ} (vals : Fin m' → Finset ℝ)
    (hhR_mem : ∀ (l : Fin m') (x : G), hR l x ∈ vals l)
    (hhR_per : ∀ l : Fin m', IsKPeriodicFunc (d - 1) (hR l))
    (hhR_pw : ∀ l₁ l₂ : Fin m', l₁ ≠ l₂ →
      (funcStabilizer (hR l₁) ⊔ funcStabilizer (hR l₂)).FiniteIndex)
    (hconv_sum : ∀ i : Fin k, (1 : G → ℝ) = ∑ l : Fin m', finsetIndConv (F i) (hR l)) :
    ∃ ft : Fin m' → G → ℝ,
      (∀ (l : Fin m') (x : G), ft l x ∈ vals l) ∧
      (∀ l : Fin m', (funcStabilizer (ft l)).FiniteIndex) ∧
      (∀ i : Fin k, finsetIndConv (F i) (∑ l : Fin m', ft l) = 1) := by
  classical
  have hconv_bdd : ∀ (i : Fin k) (l : Fin m'),
      Bornology.IsBounded (Set.range (finsetIndConv (F i) (hR l))) := fun i l ↦ by
    have hvals_ne : (vals l).Nonempty := ⟨hR l 0, hhR_mem l 0⟩
    let L := (vals l).min' hvals_ne; let U := (vals l).max' hvals_ne
    refine (Metric.isBounded_Icc (((F i).card : ℝ) * L) (((F i).card : ℝ) * U)).subset ?_
    rintro _ ⟨x, rfl⟩; simp only [finsetIndConv_apply, Set.mem_Icc]
    have hlo : ∑ _ ∈ F i, L ≤ ∑ y ∈ F i, hR l (x - y) :=
      Finset.sum_le_sum fun y _ ↦ Finset.min'_le _ _ (hhR_mem l (x - y))
    have hhi : ∑ y ∈ F i, hR l (x - y) ≤ ∑ _ ∈ F i, U :=
      Finset.sum_le_sum fun y _ ↦ Finset.le_max' _ _ (hhR_mem l (x - y))
    simpa [Finset.sum_const, nsmul_eq_mul] using And.intro hlo hhi
  have hconv_fi : ∀ (i : Fin k) (l : Fin m'),
      (funcStabilizer (finsetIndConv (F i) (hR l))).FiniteIndex := fun i ↦
    finiteIndex_stabilizer_of_sum_bounded (hconv_sum i) (hconv_bdd i)
      (fun l₁ l₂ hlt ↦ by
        have _ := hhR_pw l₁ l₂ hlt.ne
        exact AddSubgroup.finiteIndex_of_le (sup_le_sup (funcStabilizer_le_finsetIndConv (F i) _)
          (funcStabilizer_le_finsetIndConv (F i) _))) finiteIndex_funcStabilizer_one
  let gInd : Fin k → G → ℝ := fun i ↦ Set.indicator (F i : Set G) (1 : G → ℝ)
  have hgInd_supp : ∀ i : Fin k, (Function.support (gInd i)).Finite := fun i ↦
    (F i).finite_toSet.subset Set.support_indicator_subset
  have hlift : ∀ l : Fin m', ∃ f : G → ℝ, (∀ x, f x ∈ vals l) ∧ (funcStabilizer f).FiniteIndex ∧
      ∀ i : Fin k, finsetIndConv (F i) f = finsetIndConv (F i) (hR l) := fun l ↦ by
    obtain ⟨f, hf_mem, _, hf_fi, hf_conv⟩ := pred_to_d_periodic_functions_fg hG (vals l) gInd
      hgInd_supp (hhR_mem l) (hhR_per l) (fun i ↦ by simpa [gInd] using hconv_fi i l)
    exact ⟨f, hf_mem, hf_fi, fun i ↦ by simpa [gInd] using hf_conv i⟩
  choose ft hft_mem hft_fi hft_conv using hlift
  refine ⟨ft, hft_mem, hft_fi, fun i ↦ funext fun x ↦ ?_⟩
  simp only [finsetIndConv_apply, Finset.sum_apply, Pi.one_apply]; rw [Finset.sum_comm]
  have h2 : ∑ l : Fin m', ∑ y ∈ F i, ft l (x - y) = ∑ l : Fin m', finsetIndConv (F i) (hR l) x :=
    Finset.sum_congr rfl fun l _ ↦ congrFun (hft_conv l i) x
  rw [h2, ← Finset.sum_apply, ← hconv_sum i, Pi.one_apply]

private theorem lift_int_jointCoTile_in {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {d k r : ℕ} (hG : Module.rank ℤ G = (d : Cardinal)) (F : Fin k → Finset G)
    {f : G → ℤ} (hf : IsJointIntCoTile F f) {fs : Fin r → G → ℤ}
    (hfs_per : ∀ j : Fin r, IsKPeriodicFunc (d - 1) (fs j)) (hf_sum : f = ∑ j : Fin r, fs j)
    {U : Finset ℤ} (hU : ∀ (S : Finset (Fin r)) (x : G), (∑ j ∈ S, fs j x) ∈ U) :
    ∃ (m' : ℕ) (fZ : Fin m' → G → ℤ),
      (∀ (l : Fin m') (x : G), fZ l x ∈ U) ∧
      IsJointIntCoTile F (∑ l : Fin m', fZ l) ∧
      IsKPeriodicFunc d (∑ l : Fin m', fZ l) ∧
      (funcStabilizer (∑ l : Fin m', fZ l)).FiniteIndex := by
  classical
  let fsR : Fin r → G → ℝ := fun j x ↦ (fs j x : ℝ)
  obtain ⟨m', hR, P, _, hP_disj, hP_bi, hhR_eq, hhR_per, hhR_pw⟩ :=
    merge_pred_periodic_family hG fsR fun j ↦ isKPeriodicFunc_intCast (hfs_per j)
  let hZ : Fin m' → G → ℤ := fun l ↦ ∑ j ∈ P l, fs j
  have hhR_cast : ∀ (l : Fin m') (x : G), hR l x = (hZ l x : ℝ) := fun l x ↦ by
    rw [hhR_eq l, Finset.sum_apply]; simp only [hZ, Finset.sum_apply, fsR, Int.cast_sum]
  let valsR : Finset ℝ := U.image (Int.cast : ℤ → ℝ)
  have hhR_mem : ∀ (l : Fin m') (x : G), hR l x ∈ valsR := fun l x ↦ by
    rw [hhR_cast l x]; refine Finset.mem_image.mpr ⟨hZ l x, ?_, rfl⟩
    simpa [hZ, Finset.sum_apply] using hU (P l) x
  have hf_eq_sum_hZ : f = ∑ l : Fin m', hZ l := by
    ext x; rw [hf_sum, Finset.sum_apply, Finset.sum_apply, ← hP_bi,
      Finset.sum_biUnion (fun a _ b _ hab ↦ hP_disj hab)]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [hZ, Finset.sum_apply]
  have hconv_sum : ∀ i : Fin k,
      (1 : G → ℝ) = ∑ l : Fin m', finsetIndConv (F i) (hR l) := fun i ↦ by
    ext x; rw [Pi.one_apply, Finset.sum_apply]
    have hfi := congrFun (hf.2 i) x; rw [finsetIndConv_apply, Pi.one_apply] at hfi
    have hreal : (∑ y ∈ F i, (f (x - y) : ℝ)) = 1 := by exact_mod_cast hfi
    rw [← hreal]; simp only [finsetIndConv_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hf_eq_sum_hZ, Finset.sum_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (hhR_cast l (x - y)).symm
  obtain ⟨ft, hft_mem, hft_fi, hft_conv⟩ :=
    lift_merged_pred_periodic_family hG F (fun _ ↦ valsR) hhR_mem hhR_per hhR_pw hconv_sum
  let fZ : Fin m' → G → ℤ := fun l x ↦ ⌊ft l x⌋
  have hfZ_cast : ∀ (l : Fin m') (x : G), (fZ l x : ℝ) = ft l x := fun l x ↦ by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (hft_mem l x)
    simp only [fZ, ← hz, Int.floor_intCast]
  have hfZ_mem : ∀ (l : Fin m') (x : G), fZ l x ∈ U := fun l x ↦ by
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (hft_mem l x)
    rwa [show fZ l x = z from Int.cast_injective ((hfZ_cast l x).trans hzeq.symm)]
  have hfZ_fi : ∀ l : Fin m', (funcStabilizer (fZ l)).FiniteIndex := fun l ↦ by
    rw [show funcStabilizer (fZ l) = funcStabilizer (ft l) by
      ext v; simp only [mem_funcStabilizer_iff]
      exact forall_congr' fun x ↦ ⟨fun h ↦ by rw [← hfZ_cast, ← hfZ_cast, h],
        fun h ↦ Int.cast_injective (by rw [hfZ_cast, hfZ_cast, h])⟩]
    exact hft_fi l
  have hUne : U.Nonempty := ⟨0, by simpa using hU ∅ 0⟩
  have hfZ_bdd : ∀ l : Fin m', Bornology.IsBounded (Set.range (fZ l)) := fun l ↦
    (Metric.isBounded_Icc (U.min' hUne) (U.max' hUne)).subset fun _ ⟨x, hx⟩ ↦
      hx ▸ ⟨Finset.min'_le _ _ (hfZ_mem l x), Finset.le_max' _ _ (hfZ_mem l x)⟩
  let f_tilde : G → ℤ := ∑ l : Fin m', fZ l
  have hft_bdd : Bornology.IsBounded (Set.range f_tilde) :=
    (funext fun x ↦ by simp [f_tilde, Finset.sum_apply] : (fun x ↦ ∑ l, fZ l x) = f_tilde) ▸
      isBounded_range_finset_sum_int Finset.univ fun l _ ↦ hfZ_bdd l
  have _ := AddSubgroup.finiteIndex_iInf hfZ_fi
  have hft_fi_all : (funcStabilizer f_tilde).FiniteIndex := AddSubgroup.finiteIndex_of_le
    (H := ⨅ l : Fin m', funcStabilizer (fZ l)) fun v hv ↦ mem_funcStabilizer_iff.mpr fun x ↦ by
      simp only [f_tilde, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ ↦
        mem_funcStabilizer_iff.mp (AddSubgroup.mem_iInf.mp hv l) x
  refine ⟨m', fZ, hfZ_mem, isJointIntCoTile_iff.mpr ⟨hft_bdd, fun i ↦ funext fun x ↦ ?_⟩,
    isKPeriodicFunc_iff.mpr ((finiteIndex_iff_le_rank_of_fg hG _).mp hft_fi_all), hft_fi_all⟩
  have hreal : ((finsetIndConv (F i) f_tilde x : ℤ) : ℝ) = 1 := by
    have hci := congrFun (hft_conv i) x; simp only [finsetIndConv_apply, Pi.one_apply] at hci ⊢
    rw [Int.cast_sum, ← hci]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [f_tilde, Finset.sum_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun l _ ↦ hfZ_cast l (x - y)
  exact_mod_cast hreal

/-- On any finitely generated abelian group `G` of `ℤ`-rank `d`, if `F : Fin k → Finset G` admits
an integer-valued joint co-tile `f` decomposing as `f = ∑ j : Fin r, fs j` with each
`fs j : G → ℤ` bounded and `(d - 1)`-periodic, then `F` admits a `d`-periodic integer-valued
joint co-tile `f_tilde` with finite-index stabilizer. -/
theorem from_piecewise_periodic_intCoTile_to_periodic_fg {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] {d k r : ℕ} (hG : Module.rank ℤ G = (d : Cardinal)) (F : Fin k → Finset G)
    {f : G → ℤ} (hf : IsJointIntCoTile F f) {fs : Fin r → G → ℤ}
    (hfs_bdd : ∀ j : Fin r, Bornology.IsBounded (Set.range (fs j)))
    (hfs_per : ∀ j : Fin r, IsKPeriodicFunc (d - 1) (fs j))
    (hf_sum : f = ∑ j : Fin r, fs j) :
    ∃ f_tilde : G → ℤ,
      IsJointIntCoTile F f_tilde ∧ IsKPeriodicFunc d f_tilde ∧
      (funcStabilizer f_tilde).FiniteIndex := by
  classical
  choose L hL using fun j : Fin r ↦ (hfs_bdd j).bddBelow
  choose U hU using fun j : Fin r ↦ (hfs_bdd j).bddAbove
  let L₀ : ℤ := ∑ j : Fin r, min (L j) 0
  let U₀ : ℤ := ∑ j : Fin r, max (U j) 0
  have hsub_mem : ∀ (S : Finset (Fin r)) (x : G), (∑ j ∈ S, fs j x) ∈ Finset.Icc L₀ U₀ :=
    fun S x ↦ Finset.mem_Icc.mpr ⟨by
      calc L₀ ≤ ∑ j ∈ S, min (L j) 0 := Finset.sum_le_sum_of_subset_of_nonpos
            (Finset.subset_univ S) fun j _ _ ↦ min_le_right _ _
        _ ≤ ∑ j ∈ S, fs j x :=
            Finset.sum_le_sum fun j _ ↦ (min_le_left _ _).trans (hL j ⟨x, rfl⟩),
      by
      calc ∑ j ∈ S, fs j x ≤ ∑ j ∈ S, max (U j) 0 :=
            Finset.sum_le_sum fun j _ ↦ (hU j ⟨x, rfl⟩).trans (le_max_left _ _)
        _ ≤ U₀ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ S) fun j _ _ ↦ le_max_right _ _⟩
  obtain ⟨_, fZ, _, hco, hper, hfi⟩ :=
    lift_int_jointCoTile_in hG F hf hfs_per hf_sum hsub_mem
  exact ⟨∑ l, fZ l, hco, hper, hfi⟩

/-- On `ℤ^d`, if `F : Fin k → Finset (Fin d → ℤ)` admits an integer-valued joint co-tile `f`
decomposing as a finite sum of bounded `(d - 1)`-periodic integer-valued functions, then `F`
admits a `d`-periodic integer-valued joint co-tile with finite-index stabilizer. -/
theorem from_piecewise_periodic_intCoTile_to_periodic {d k r : ℕ}
    (F : Fin k → Finset (Fin d → ℤ)) {f : (Fin d → ℤ) → ℤ} (hf : IsJointIntCoTile F f)
    {fs : Fin r → (Fin d → ℤ) → ℤ}
    (hfs_bdd : ∀ j : Fin r, Bornology.IsBounded (Set.range (fs j)))
    (hfs_per : ∀ j : Fin r, IsKPeriodicFunc (d - 1) (fs j)) (hf_sum : f = ∑ j : Fin r, fs j) :
    ∃ f_tilde : (Fin d → ℤ) → ℤ,
      IsJointIntCoTile F f_tilde ∧ IsKPeriodicFunc d f_tilde ∧
      (funcStabilizer f_tilde).FiniteIndex :=
  from_piecewise_periodic_intCoTile_to_periodic_fg (rank_int_pi_fin d) F hf hfs_bdd hfs_per hf_sum

/-- On any finitely generated abelian group `G` of `ℤ`-rank `d`, if a finite family
`F : Fin k → Finset G` admits a piecewise `(d - 1)`-periodic joint co-tile, then it admits a
`d`-periodic joint co-tile `A'` with
`(funcStabilizer (Set.indicator A' (1 : G → ℤ))).FiniteIndex`. -/
theorem from_piecewise_periodic_to_periodic_fg {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {d k : ℕ} (hG : Module.rank ℤ G = (d : Cardinal)) (F : Fin k → Finset G)
    (hA : ∃ A : Set G, IsJointCoTile (fun i ↦ (F i : Set G)) A ∧ IsPiecewiseKPeriodic (d - 1) A) :
    ∃ A' : Set G, IsJointCoTile (fun i ↦ (F i : Set G)) A' ∧ IsKPeriodicSet d A' ∧
      (funcStabilizer (Set.indicator A' (1 : G → ℤ))).FiniteIndex := by
  classical
  rcases k with _ | k'
  · refine ⟨Set.univ, isJointCoTile_iff.mpr fun i ↦ Fin.elim0 i,
      isKPeriodicSet_iff.mpr ⟨⊤, by
        rw [(finiteIndex_iff_rank_eq_of_fg hG (⊤ : AddSubgroup G)).mp inferInstance],
        by ext x; simp⟩, ?_⟩
    rw [show funcStabilizer (Set.indicator (Set.univ : Set G) (1 : G → ℤ)) = ⊤ by ext v; simp]
    infer_instance
  obtain ⟨A, hA_co, hA_pw⟩ := hA
  obtain ⟨r, fZ₀, hfZ_01, hfZ_per, hA_sum⟩ :=
    isPiecewiseKPeriodic_iff_exists_sum_indicator.mp hA_pw
  have hf_int : IsJointIntCoTile F (Set.indicator A (1 : G → ℤ)) :=
    isJointIntCoTile_iff.mpr ⟨isBounded_range_indicator_int A,
      fun i ↦ (isCoTile_coe_iff_finsetIndConv_int_eq_one (F i) A).mp (hA_co i)⟩
  have hsub_01 : ∀ (S : Finset (Fin r)) (x : G), (∑ j ∈ S, fZ₀ j x) ∈ ({0, 1} : Finset ℤ) :=
    fun S x ↦ by
      have hnn : ∀ j : Fin r, 0 ≤ fZ₀ j x := fun j ↦ by rcases hfZ_01 j x with h | h <;> omega
      have hsum_A : ∑ j : Fin r, fZ₀ j x = Set.indicator A (1 : G → ℤ) x := by
        have := congrFun hA_sum x; rw [Finset.sum_apply] at this; exact this.symm
      have hle1 : ∑ j ∈ S, fZ₀ j x ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦ hnn j).trans
          (by rw [hsum_A]; by_cases hx : x ∈ A <;> simp [hx])
      have hge0 : 0 ≤ ∑ j ∈ S, fZ₀ j x := Finset.sum_nonneg fun j _ ↦ hnn j
      rcases (show ∑ j ∈ S, fZ₀ j x = 0 ∨ ∑ j ∈ S, fZ₀ j x = 1 by omega) with h | h <;> simp [h]
  obtain ⟨m', fZ, hfZ_mem, hco_tilde, hper_tilde, hfi_tilde⟩ :=
    lift_int_jointCoTile_in hG F hf_int hfZ_per hA_sum hsub_01
  let f_tilde : G → ℤ := ∑ l : Fin m', fZ l
  have hfZ_nn : ∀ (l : Fin m') (x : G), 0 ≤ fZ l x := fun l x ↦ by
    rcases Finset.mem_insert.mp (hfZ_mem l x) with h | h
    · omega
    · simp only [Finset.mem_singleton] at h; omega
  have hft_nn : ∀ x : G, 0 ≤ f_tilde x := fun x ↦ by
    dsimp only [f_tilde]; rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ ↦ hfZ_nn l x
  have hF0_ne : (F 0).Nonempty := by
    by_contra hemp; have h0 := congrFun (hf_int.2 0) 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at h0; simp [finsetIndConv_apply] at h0
  obtain ⟨u₀, hu₀⟩ := hF0_ne
  have hft_01 : ∀ x : G, f_tilde x = 0 ∨ f_tilde x = 1 := fun x ↦ by
    have hle1 : f_tilde x ≤ 1 := by
      have hconv0 := congrFun (hco_tilde.2 0) (x + u₀)
      rw [finsetIndConv_apply, Pi.one_apply] at hconv0
      simpa [add_sub_cancel_right] using (Finset.single_le_sum (f := fun y ↦ f_tilde (x + u₀ - y))
        (fun y _ ↦ hft_nn (x + u₀ - y)) hu₀).trans hconv0.le
    have hge0 := hft_nn x; omega
  let A' : Set G := {x : G | f_tilde x = 1}
  have hA'_ind : Set.indicator A' (1 : G → ℤ) = f_tilde := funext fun x ↦ by
    rcases hft_01 x with h0 | h1
    · simp [show x ∉ A' by simp [A', h0], h0]
    · simp [show x ∈ A' from h1, h1]
  exact ⟨A', isJointCoTile_iff.mpr fun i ↦
    (isCoTile_coe_iff_finsetIndConv_int_eq_one (F i) A').mpr (hA'_ind.symm ▸ hco_tilde.2 i),
    isKPeriodicSet_iff_isKPeriodicFunc_indicator.mpr (hA'_ind.symm ▸ hper_tilde),
    hA'_ind.symm ▸ hfi_tilde⟩

/-- If `F : Fin k → Finset (Fin d → ℤ)` admits a piecewise `(d - 1)`-periodic joint co-tile, then
it admits a `d`-periodic joint co-tile. -/
theorem from_piecewise_periodic_to_periodic {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ))
    (hA : ∃ A : Set (Fin d → ℤ),
      IsJointCoTile (fun i ↦ (F i : Set (Fin d → ℤ))) A ∧ IsPiecewiseKPeriodic (d - 1) A) :
    ∃ A' : Set (Fin d → ℤ),
      IsJointCoTile (fun i ↦ (F i : Set (Fin d → ℤ))) A' ∧ IsKPeriodicSet d A' :=
  let ⟨A', hco, hper, _⟩ := from_piecewise_periodic_to_periodic_fg (rank_int_pi_fin d) F hA
  ⟨A', hco, hper⟩

end LiftingToPeriodic

/-! ### 2. Periodic joint co-tile corollaries and integer-valued co-tile example -/

section CorollariesAndSec81Example

/-- If `2 ≤ d` and `F : Fin (d - 1) → Finset (Fin d → ℤ)` has property `(⋆)` and admits a joint
co-tile, then it admits a `d`-periodic joint co-tile. -/
theorem property_star_admits_periodic_jointCoTile {d : ℕ} (hd : 2 ≤ d)
    {F : Fin (d - 1) → Finset (Fin d → ℤ)} (hstar : HasPropertyStar F)
    (hA : ∃ A : Set (Fin d → ℤ), IsJointCoTile (fun j ↦ (F j : Set (Fin d → ℤ))) A) :
    ∃ A' : Set (Fin d → ℤ),
      IsJointCoTile (fun j ↦ (F j : Set (Fin d → ℤ))) A' ∧ IsKPeriodicSet d A' :=
  let ⟨A, hA_co⟩ := hA
  from_piecewise_periodic_to_periodic F
    ⟨A, hA_co, property_star_implies_piecewise_periodic hd hstar hA_co⟩

/-- For `2 ≤ d` and a finite tile `{0} ⊂neqq F ⊂ ℤ^d`, `F` tiles `ℤ^d` periodically if and only
if there exist `d - 2` finite tiles `B_0, …, B_{d - 3}` and a set `A ⊆ ℤ^d` such that
`(B_0, …, B_{d - 3}, F)` has property `(⋆)` and `A` is a joint co-tile for `F` and all `B_j`. -/
theorem tilesPeriodically_iff_exists_property_star {d : ℕ} (hd : 2 ≤ d)
    {F : Finset (Fin d → ℤ)} (h0 : (0 : Fin d → ℤ) ∈ F) (hne : (puncturedTile F).Nonempty) :
    TilesPeriodically d (F : Set (Fin d → ℤ)) ↔
      ∃ (B : Fin (d - 2) → Finset (Fin d → ℤ)) (A : Set (Fin d → ℤ)),
        HasPropertyStar (d := d)
          (fun j : Fin (d - 1) ↦ if h : j.1 < d - 2 then B ⟨j.1, h⟩ else F) ∧
        IsCoTile (F : Set (Fin d → ℤ)) A ∧
        ∀ j : Fin (d - 2), IsCoTile (B j : Set (Fin d → ℤ)) A := by
  refine ⟨fun hper ↦ ?_, fun ⟨B, A, hstar, hFA, hBA⟩ ↦ ?_⟩
  · obtain ⟨A, hFA, hAper⟩ := tilesPeriodically_iff.mp hper
    obtain ⟨Bfull, _, hBfull_co, _, hBfull_star⟩ := exists_brother_tiles h0 hne hFA hAper
    let B : Fin (d - 2) → Finset (Fin d → ℤ) := fun j ↦ Bfull ⟨j.1, by omega⟩
    have hfun_eq : (fun j : Fin (d - 1) ↦ if h : j.1 < d - 2 then B ⟨j.1, h⟩ else F) =
        (fun j : Fin (d - 1) ↦ if j.1 < d - 2 then Bfull j else F) := by
      ext j; by_cases h : j.1 < d - 2 <;> simp [B, h]
    exact ⟨B, A, hfun_eq ▸ hBfull_star, hFA, fun j ↦ hBfull_co ⟨j.1, by omega⟩⟩
  · let G : Fin (d - 1) → Finset (Fin d → ℤ) :=
      fun j ↦ if h : j.1 < d - 2 then B ⟨j.1, h⟩ else F
    have hG_co : IsJointCoTile (fun j ↦ (G j : Set (Fin d → ℤ))) A :=
      isJointCoTile_iff.mpr fun j ↦ by
        dsimp only [G]; split_ifs with h
        · exact hBA ⟨j.1, h⟩
        · exact hFA
    obtain ⟨A', hA'_co, hA'_per⟩ := property_star_admits_periodic_jointCoTile hd hstar ⟨A, hG_co⟩
    exact tilesPeriodically_iff.mpr
      ⟨A', by simpa [G] using isJointCoTile_iff.mp hA'_co ⟨d - 2, by omega⟩, hA'_per⟩

/-- A finite set `{0} ⊂neqq F ⊂ ℤ^3` tiles `ℤ^3` periodically if and only if there exist
`F' : Finset (Fin 3 → ℤ)` and `A : Set (Fin 3 → ℤ)` such that `(F', F)` has property `(⋆)` and
`A` is a joint co-tile for `F` and `F'`. -/
theorem tilesPeriodically_z3_iff_exists_property_star {F : Finset (Fin 3 → ℤ)}
    (h0 : (0 : Fin 3 → ℤ) ∈ F) (hne : (puncturedTile F).Nonempty) :
    TilesPeriodically 3 (F : Set (Fin 3 → ℤ)) ↔
      ∃ (F' : Finset (Fin 3 → ℤ)) (A : Set (Fin 3 → ℤ)),
        HasPropertyStar (d := 3) ![F', F] ∧
        IsCoTile (F : Set (Fin 3 → ℤ)) A ∧ IsCoTile (F' : Set (Fin 3 → ℤ)) A := by
  rw [tilesPeriodically_iff_exists_property_star (by omega) h0 hne]
  refine ⟨fun ⟨B, A, hstar, hFA, hBA⟩ ↦ ⟨B 0, A, ?_, hFA, hBA 0⟩,
    fun ⟨F', A, hstar, hFA, hF'A⟩ ↦ ⟨fun _ ↦ F', A, ?_, hFA, fun _ ↦ hF'A⟩⟩
  · convert hstar using 1; ext j; fin_cases j <;> simp
  · convert hstar using 1; ext j; fin_cases j <;> simp

/-- The finite tile `F = {0, 1, 3, 4, 6, 7} ⊂ ℤ` (`{0, 1} ⊕ {0, 3, 6}`), which admits an
integer-valued co-tile yet does not tile `ℤ`. -/
def sec81ExampleTile : Finset ℤ := {0, 1, 3, 4, 6, 7}
theorem sec81ExampleTile_def : sec81ExampleTile = ({0, 1, 3, 4, 6, 7} : Finset ℤ) := by rfl

/-- The integer-valued co-tile `f = 1_{2ℤ} - 1_{{0, 1, 2} ⊕ 9ℤ}` for `sec81ExampleTile`. -/
noncomputable def sec81IntCoTile : ℤ → ℤ :=
  Set.indicator {n : ℤ | 2 ∣ n} (1 : ℤ → ℤ) -
    Set.indicator {n : ℤ | n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2} (1 : ℤ → ℤ)

theorem sec81IntCoTile_def :
    sec81IntCoTile = Set.indicator {n : ℤ | 2 ∣ n} (1 : ℤ → ℤ) -
      Set.indicator {n : ℤ | n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2} (1 : ℤ → ℤ) := by rfl

@[simp, grind =]
theorem sec81IntCoTile_apply (n : ℤ) :
    sec81IntCoTile n =
      Set.indicator {m : ℤ | 2 ∣ m} (1 : ℤ → ℤ) n -
        Set.indicator {m : ℤ | m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 2} (1 : ℤ → ℤ) n := by rfl

/-- The finite set `{0, 1, 3, 4, 6, 7}` does not tile `ℤ`. -/
theorem not_tiles_sec81ExampleTile : ¬ Tiles (sec81ExampleTile : Set ℤ) := by
  rintro ⟨A, hA⟩
  have hconv := (isCoTile_coe_iff_finsetIndConv_int_eq_one sec81ExampleTile A).mp hA
  let g : ℤ → ℤ := fun n ↦
    Set.indicator A (1 : ℤ → ℤ) n + Set.indicator A (1 : ℤ → ℤ) (n - 3) +
      Set.indicator A (1 : ℤ → ℤ) (n - 6)
  have hg_pair : ∀ n : ℤ, g n + g (n - 1) = 1 := fun n ↦ by
    have hn := congrFun hconv n
    rw [sec81ExampleTile_def, finsetIndConv_apply, Pi.one_apply] at hn
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      sub_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Int.reduceEq, or_self,
      not_false_eq_true] at hn
    dsimp only [g]
    rw [show n - 1 - 3 = n - 4 by ring, show n - 1 - 6 = n - 7 by ring]; linarith
  have hg_per2 : ∀ n : ℤ, g (n + 2) = g n := fun n ↦ by
    have h1 := hg_pair (n + 2); have h2 := hg_pair (n + 1)
    rw [show n + 2 - 1 = n + 1 by ring] at h1; rw [show n + 1 - 1 = n by ring] at h2; omega
  obtain ⟨y, ⟨_, hyA⟩, _⟩ := isCoTile_coe_iff_existsUnique_mem.mp hA 0
  let a : ℤ := 0 - y
  have hind_nn : ∀ m : ℤ, 0 ≤ Set.indicator A (1 : ℤ → ℤ) m := fun m ↦ by
    by_cases h : m ∈ A <;> simp [h]
  have hga : 1 ≤ g a := by
    have h1 : Set.indicator A (1 : ℤ → ℤ) a = 1 := by
      rw [Set.indicator_of_mem (show a ∈ A from hyA), Pi.one_apply]
    dsimp only [g]; linarith [hind_nn (a - 3), hind_nn (a - 6)]
  have hga3 : 1 ≤ g (a + 3) := by
    have h2 : Set.indicator A (1 : ℤ → ℤ) (a + 3 - 3) = 1 := by
      rw [Set.indicator_of_mem (show a + 3 - 3 ∈ A by simpa [a] using hyA), Pi.one_apply]
    dsimp only [g]; linarith [hind_nn (a + 3), hind_nn (a + 3 - 6)]
  have hsum_a3 := hg_pair (a + 3)
  rw [show a + 3 - 1 = a + 2 by ring, hg_per2 a] at hsum_a3; omega

/-- The function `sec81IntCoTile` is a bounded integer-valued co-tile for
`sec81ExampleTile = {0, 1, 3, 4, 6, 7}`. -/
theorem isIntCoTile_sec81ExampleTile : IsIntCoTile sec81ExampleTile sec81IntCoTile := by
  let S9 : Set ℤ := {m : ℤ | m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 2}
  refine isIntCoTile_iff.mpr ⟨?_, ?_⟩
  · refine (Metric.isBounded_Icc (-1 : ℤ) 1).subset fun _ ⟨n, hn⟩ ↦ ?_
    rw [← hn, sec81IntCoTile_apply, Set.mem_Icc]
    have h1 : 0 ≤ Set.indicator {m : ℤ | 2 ∣ m} (1 : ℤ → ℤ) n ∧
        Set.indicator {m : ℤ | 2 ∣ m} (1 : ℤ → ℤ) n ≤ 1 := by by_cases h : 2 ∣ n <;> simp [h]
    have h2 : 0 ≤ Set.indicator S9 (1 : ℤ → ℤ) n ∧ Set.indicator S9 (1 : ℤ → ℤ) n ≤ 1 := by
      by_cases h : n ∈ S9
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]; simp
    change -1 ≤ _ - Set.indicator S9 (1 : ℤ → ℤ) n ∧ _ - Set.indicator S9 (1 : ℤ → ℤ) n ≤ 1
    omega
  · ext n
    rw [sec81ExampleTile_def, finsetIndConv_apply, Pi.one_apply]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      sub_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Int.reduceEq, or_self,
      not_false_eq_true, sec81IntCoTile_apply]
    let e : ℤ → ℤ := Set.indicator {m : ℤ | 2 ∣ m} (1 : ℤ → ℤ)
    let t : ℤ → ℤ := Set.indicator S9 (1 : ℤ → ℤ)
    have he_pair : ∀ m : ℤ, e m + e (m - 1) = 1 := fun m ↦ by
      dsimp only [e]; by_cases h : 2 ∣ m <;>
        [simp [h, show ¬ (2 : ℤ) ∣ m - 1 by omega]; simp [h, show (2 : ℤ) ∣ m - 1 by omega]]
    have ht_triple : ∀ m : ℤ, t m + t (m - 3) + t (m - 6) = 1 := fun m ↦ by
      dsimp only [t]
      by_cases h0 : m ∈ S9
      · have h3 : m - 3 ∉ S9 := by simp only [S9, Set.mem_ofPred_eq] at h0 ⊢; omega
        have h6 : m - 6 ∉ S9 := by simp only [S9, Set.mem_ofPred_eq] at h0 ⊢; omega
        rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h3, Set.indicator_of_notMem h6]; simp
      · by_cases h3 : m - 3 ∈ S9
        · have h6 : m - 6 ∉ S9 := by simp only [S9, Set.mem_ofPred_eq] at h3 ⊢; omega
          rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h3,
            Set.indicator_of_notMem h6]; simp
        · have h6 : m - 6 ∈ S9 := by simp only [S9, Set.mem_ofPred_eq] at h0 h3 ⊢; omega
          rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h3,
            Set.indicator_of_mem h6]; simp
    have he1 := he_pair n; have he2 := he_pair (n - 3); have he3 := he_pair (n - 6)
    have ht1 := ht_triple n; have ht2 := ht_triple (n - 1)
    rw [show n - 3 - 1 = n - 4 by ring] at he2
    rw [show n - 6 - 1 = n - 7 by ring] at he3
    rw [show n - 1 - 3 = n - 4 by ring, show n - 1 - 6 = n - 7 by ring] at ht2
    change (e n - t n) + ((e (n - 1) - t (n - 1)) + ((e (n - 3) - t (n - 3)) +
      ((e (n - 4) - t (n - 4)) + ((e (n - 6) - t (n - 6)) + (e (n - 7) - t (n - 7)))))) = 1
    linarith

end CorollariesAndSec81Example

end Papers.arxiv_2301_11255
