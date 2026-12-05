module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HolomorphicSemigroup.DefiningFunction
public import PaperLib.Dynamics.HolomorphicSemigroup.Koenigs
public import Papers.arxiv_2311_04134.CanonicalKoenigs

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Topology.FilledHull

/-!
# One-Parameter Semigroup Models and Embeddability (`arXiv:2311.04134`)

Formalization of `main.tex`, Section 2.5 (lines 498–560):
semigroup bridge (`def:semigroup`), canonical Abel equation (`\eqref{EQ_Abel-eq-for-semigroup}`),
semigroup uniqueness (`CR_uniquesemigroup`), and starlike-at-infinity embeddability criteria
(`RM_emb-ty_via_K-dom`) with uniqueness up to disc automorphism conjugation.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

/-! ### Continuous One-Parameter Semigroups in `UnivalentSelfMap unitDisc` (`def:semigroup`) -/

section SemigroupBridge

/-- Continuous one-parameter semigroup of holomorphic self-maps of `unitDisc`
(Definition `\label{def:semigroup}`). -/
abbrev ContinuousOneParamSemigroup (Φ : ℝ → ℂ → ℂ) : Prop :=
  Complex.IsHolomorphicSemigroup Φ

/-- View `Φ t` (`t ≥ 0`) of a continuous one-parameter semigroup as a `UnivalentSelfMap`. -/
@[expose] def semigroupSelfMap {Φ : ℝ → ℂ → ℂ} (hΦ : Complex.IsHolomorphicSemigroup Φ)
    {t : ℝ} (ht : 0 ≤ t) : UnivalentSelfMap unitDisc :=
  UnivalentMap.mkOfMapsTo (hΦ.differentiableOn ht) (hΦ.mapsTo ht) (hΦ.injOn ht)

@[simp, grind =]
lemma coe_semigroupSelfMap {Φ : ℝ → ℂ → ℂ} (hΦ : Complex.IsHolomorphicSemigroup Φ)
    {t : ℝ} (ht : 0 ≤ t) (z : unitDisc) : (semigroupSelfMap hΦ ht z : ℂ) = Φ t z := rfl

@[simp, grind =]
lemma semigroupSelfMap_zero {Φ : ℝ → ℂ → ℂ} (hΦ : Complex.IsHolomorphicSemigroup Φ) :
    semigroupSelfMap hΦ le_rfl = 1 :=
  UnivalentMap.ext fun z ↦ Subtype.ext (hΦ.zero_apply z.2)

lemma semigroupSelfMap_add {Φ : ℝ → ℂ → ℂ} (hΦ : Complex.IsHolomorphicSemigroup Φ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    semigroupSelfMap hΦ (add_nonneg ht hs) =
      semigroupSelfMap hΦ ht * semigroupSelfMap hΦ hs :=
  UnivalentMap.ext fun z ↦ Subtype.ext (hΦ.add_apply ht hs z.2)

/-- Right-continuity at `t → 0⁺` in `UnivalentSelfMap unitDisc`. -/
theorem tendsto_semigroupSelfMap_zero_one {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsHolomorphicSemigroup Φ) :
    Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then semigroupSelfMap hΦ ht else 1) (𝓝[≥] 0) (𝓝 1) := by
  rw [UnivalentMap.tendsto_univalentMap_iff_tendstoLocallyUniformlyOn isOpen_unitDisc,
    tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_unitDisc]
  intro K hK_sub hK_cpt
  have hΦ_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    hΦ.tendstoLocallyUniformlyOn K hK_sub hK_cpt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hΦ_unif ε hε).and self_mem_nhdsWithin] with
    t ⟨ht_unif, ht0⟩ z hzK
  have hd : (if ht : 0 ≤ t then semigroupSelfMap hΦ ht else 1) = semigroupSelfMap hΦ ht0 := by
    split_ifs <;> [rfl; contradiction]
  simpa [UnivalentMap.toComplexFun_apply_of_mem _ (hK_sub hzK), hd] using ht_unif z hzK

/-- If `semigroupSelfMap hΦ ht` is non-elliptic (`t ≥ 0`), then `0 < t` and `Φ` is non-elliptic. -/
lemma isNonEllipticSemigroup_of_isNonElliptic_selfMap {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsHolomorphicSemigroup Φ) {t : ℝ} (ht : 0 ≤ t)
    (hnt : HolSelfMap.IsNonElliptic (semigroupSelfMap hΦ ht).toHolMap) :
    0 < t ∧ Complex.IsNonEllipticSemigroup Φ := by
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h0 ↦ by
    subst h0
    exact HolSelfMap.isNonElliptic_iff_forall_ne.mp hnt ⟨0, zero_mem_unitDisc⟩ (Subtype.ext (by
      rw [UnivalentMap.coe_toHolMap, coe_semigroupSelfMap, hΦ.zero_apply zero_mem_unitDisc]))
  exact ⟨ht_pos, Complex.isNonEllipticSemigroup_iff.mpr ⟨hΦ, fun z hz ↦ ⟨t, ht_pos, fun h ↦
    HolSelfMap.isNonElliptic_iff_forall_ne.mp hnt ⟨z, hz⟩ (Subtype.ext h)⟩⟩⟩

/-- If `Φ 1` is non-elliptic, then `Φ` is a non-elliptic semigroup. -/
lemma isNonEllipticSemigroup_of_isNonElliptic_one {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsHolomorphicSemigroup Φ)
    (h1 : HolSelfMap.IsNonElliptic (semigroupSelfMap hΦ zero_le_one).toHolMap) :
    Complex.IsNonEllipticSemigroup Φ :=
  (isNonEllipticSemigroup_of_isNonElliptic_selfMap hΦ zero_le_one h1).2

/-- Every positive-time map `Φ t` (`t > 0`) of a non-elliptic semigroup is non-elliptic. -/
lemma isNonElliptic_semigroupSelfMap_of_isNonEllipticSemigroup {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsNonEllipticSemigroup Φ) {t : ℝ} (ht : 0 < t) :
    HolSelfMap.IsNonElliptic (semigroupSelfMap hΦ.isHolomorphicSemigroup ht.le).toHolMap := by
  rw [HolSelfMap.isNonElliptic_iff_forall_ne]
  intro z heq
  have hz_eq : Φ t z.1 = z.1 := congrArg Subtype.val heq
  have hflow := (Complex.isKoenigsMap_iff.mp hΦ.isKoenigsMap_koenigsMap.1).2.2 t ht.le z.1 z.2
  rw [hz_eq] at hflow
  exact ht.ne' (Complex.ofReal_eq_zero.mp (by linear_combination -hflow))

/-- A continuous one-parameter semigroup `Φ` is non-elliptic iff `Φ 1` is non-elliptic. -/
theorem isNonEllipticSemigroup_iff_isNonElliptic_one {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsHolomorphicSemigroup Φ) :
    Complex.IsNonEllipticSemigroup Φ ↔
      HolSelfMap.IsNonElliptic (semigroupSelfMap hΦ zero_le_one).toHolMap :=
  ⟨fun h ↦ isNonElliptic_semigroupSelfMap_of_isNonEllipticSemigroup h one_pos,
    isNonEllipticSemigroup_of_isNonElliptic_one hΦ⟩

end SemigroupBridge

/-! ### Embeddable Self-Maps (`def:semigroup`) -/

section Embeddable

/-- A univalent self-map `φ` is **embeddable** if `φ = Φ 1` for a continuous semigroup `Φ`. -/
@[expose] def IsEmbeddable (φ : UnivalentSelfMap unitDisc) : Prop :=
  ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ), semigroupSelfMap hΦ zero_le_one = φ

lemma isEmbeddable_def (φ : UnivalentSelfMap unitDisc) : IsEmbeddable φ ↔
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
      semigroupSelfMap hΦ zero_le_one = φ := Iff.rfl

@[simp, grind =]
lemma isEmbeddable_iff {φ : UnivalentSelfMap unitDisc} : IsEmbeddable φ ↔
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
      semigroupSelfMap hΦ zero_le_one = φ := Iff.rfl

/-- The identity self-map `1` is embeddable via the constant semigroup `fun _ z ↦ z`. -/
theorem isEmbeddable_one : IsEmbeddable (1 : UnivalentSelfMap unitDisc) := by
  let Φ : ℝ → ℂ → ℂ := fun _ z ↦ z
  have hUnif : TendstoLocallyUniformlyOn Φ id (𝓝[≥] 0) (ball 0 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun _ _ _ ↦
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦
        by simpa [Φ] using hε
  exact ⟨Φ, Complex.isHolomorphicSemigroup_iff.mpr ⟨fun _ _ ↦ ⟨differentiableOn_id, mapsTo_id _⟩,
    fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, hUnif⟩, UnivalentMap.ext fun _ ↦ rfl⟩

end Embeddable

/-! ### Canonical Abel Equation and Uniqueness (`EQ_Abel-eq-for-semigroup`, `CR_uniquesemigroup`) -/

section CanonicalAbelEquation

/-- Classification of nonempty open order-connected subsets of `ℝ` into open intervals. -/
lemma open_isOrdConnected_eq {I : Set ℝ} (hIo : IsOpen I) (hIc : OrdConnected I)
    (hIne : I.Nonempty) :
    I = Ioo (sInf I) (sSup I) ∨ I = Ioi (sInf I) ∨ I = Iio (sSup I) ∨ I = univ := by
  have hsInf : BddBelow I → ∀ x ∈ I, sInf I < x := fun hbb x hx ↦ by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hIo x hx
    exact lt_of_le_of_ne (csInf_le hbb hx) fun _ ↦ by
      linarith [csInf_le hbb (hb (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr))]
  have hsSup : BddAbove I → ∀ x ∈ I, x < sSup I := fun hba x hx ↦ by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hIo x hx
    exact lt_of_le_of_ne (le_csSup hba hx) fun _ ↦ by
      linarith [le_csSup hba (hb (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr))]
  have mem_of : ∀ x, (∃ y ∈ I, y < x) → (∃ z ∈ I, x < z) → x ∈ I :=
    fun x ⟨y, hy, hyx⟩ ⟨z, hz, hxz⟩ ↦ hIc.out hy hz ⟨hyx.le, hxz.le⟩
  by_cases hbb : BddBelow I <;> by_cases hba : BddAbove I
  · exact Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ ⟨hsInf hbb x hx, hsSup hba x hx⟩,
      fun hx ↦ mem_of x ((csInf_lt_iff hbb hIne).mp hx.1) ((lt_csSup_iff hba hIne).mp hx.2)⟩)
  · exact Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ hsInf hbb x hx,
      fun hx ↦ mem_of x ((csInf_lt_iff hbb hIne).mp hx) (not_bddAbove_iff.mp hba x)⟩))
  · exact Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ hsSup hba x hx,
      fun hx ↦ mem_of x (not_bddBelow_iff.mp hbb x) ((lt_csSup_iff hba hIne).mp hx)⟩)))
  · exact Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x ↦
      mem_of x (not_bddBelow_iff.mp hbb x) (not_bddAbove_iff.mp hba x))))

/-- Integer backward-shift exhaustion of `horizStrip (koenigsImRange (koenigsDomain Φ))`. -/
theorem iUnion_sub_nat_koenigsDomain_eq {Φ : ℝ → ℂ → ℂ} (hΦ : Complex.IsNonEllipticSemigroup Φ) :
    (⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ)) '' Complex.koenigsDomain Φ) =
      horizStrip (Complex.koenigsImRange (Complex.koenigsDomain Φ)) := by
  ext x; simp only [mem_iUnion, mem_image]
  refine ⟨fun ⟨n, u, hu, h⟩ ↦ h ▸ ⟨u, hu, by simp [sub_im]⟩, fun ⟨u, hu, huim⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (u.re - x.re)
  have hstar := (Complex.isKoenigsDomain_iff.mp hΦ.isKoenigsDomain_koenigsDomain.1).2.2.2.2
  refine ⟨n, u + ((x.re + (n : ℝ) - u.re : ℝ) : ℂ), hstar u hu _ (by linarith), ?_⟩
  apply Complex.ext <;> simp [huim]

private lemma horizStripShift_symm_iterate (J : Set ℝ) (hJ : IsOpen J) (k : ℕ)
    (y : horizStripOpen J hJ) :
    (((⇑(horizStripShift J hJ 1).symm)^[k] y : horizStripOpen J hJ) : ℂ) = (y : ℂ) - (k : ℂ) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', horizStripShift_symm_apply, ih]; push_cast; ring

/-- Horizontal-strip holomorphic model of `Φ 1` constructed from `Complex.koenigsMap Φ`. -/
lemma isHolomorphicModel_semigroup_koenigsMap {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsNonEllipticSemigroup Φ) :
    let Iset := Complex.koenigsImRange (Complex.koenigsDomain Φ)
    let hIo := hΦ.isKoenigsDomain_koenigsDomain.1.isOpen_and_ordConnected_koenigsImRange.1
    IsHolomorphicModel (semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one)
      (horizStripOpen Iset hIo)
      (fun z ↦ ⟨Complex.koenigsMap Φ z.1, ⟨Complex.koenigsMap Φ z.1, ⟨z.1, z.2, rfl⟩, rfl⟩⟩)
      (horizStripShift Iset hIo 1) := by
  intro Iset hIo
  obtain ⟨hK_diff, hK_inj, hK_flow⟩ := Complex.isKoenigsMap_iff.mp hΦ.isKoenigsMap_koenigsMap.1
  have hm : MapsTo (Complex.koenigsMap Φ) unitDisc (horizStripOpen Iset hIo) :=
    fun z hz ↦ ⟨Complex.koenigsMap Φ z, ⟨z, hz, rfl⟩, rfl⟩
  let h : unitDisc → horizStripOpen Iset hIo := fun z ↦
    ⟨Complex.koenigsMap Φ z.1, ⟨Complex.koenigsMap Φ z.1, ⟨z.1, z.2, rfl⟩, rfl⟩⟩
  refine ⟨mdifferentiable_unitDisc_mk hK_diff hm,
    fun z₁ z₂ heq ↦ Subtype.ext (hK_inj z₁.2 z₂.2 (congrArg Subtype.val heq)),
    fun z ↦ Subtype.ext ?_, eq_univ_of_forall fun w ↦ ?_⟩
  · change Complex.koenigsMap Φ (Φ 1 z.1) = Complex.koenigsMap Φ z.1 + (1 : ℂ)
    simpa [Complex.ofReal_one] using hK_flow 1 zero_le_one z.1 z.2
  · have hw : (w : ℂ) ∈ horizStrip Iset := w.2
    rw [← iUnion_sub_nat_koenigsDomain_eq hΦ] at hw
    obtain ⟨n, u, ⟨z, hz, rfl⟩, hzu⟩ := mem_iUnion.mp hw
    refine mem_iUnion.mpr ⟨n, h ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, Subtype.ext ?_⟩
    rw [horizStripShift_symm_iterate]; exact hzu

private noncomputable def imShiftEquiv {Iset Jset : Set ℝ} (hI : IsOpen Iset) (hJ : IsOpen Jset)
    (c : ℝ) (hIJ : ∀ y ∈ Iset, y - c ∈ Jset) (hJI : ∀ y ∈ Jset, y + c ∈ Iset) :
    horizStripOpen Iset hI ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen Jset hJ :=
  opensBiholomorph (f := fun w ↦ w - (c : ℂ) * I) (g := fun w ↦ w + (c : ℂ) * I)
    (differentiableOn_id.sub (differentiableOn_const _))
    (differentiableOn_id.add (differentiableOn_const _))
    (fun w (hw : w.im ∈ Iset) ↦ by simpa [sub_im] using hIJ w.im hw)
    (fun w (hw : w.im ∈ Jset) ↦ by simpa [add_im] using hJI w.im hw)
    (fun w _ ↦ sub_add_cancel w _) (fun w _ ↦ add_sub_cancel_right w _)

private lemma imShiftEquiv_conj {Iset Jset : Set ℝ} (hI : IsOpen Iset) (hJ : IsOpen Jset)
    (c : ℝ) (hIJ : ∀ y ∈ Iset, y - c ∈ Jset) (hJI : ∀ y ∈ Jset, y + c ∈ Iset) :
    ((imShiftEquiv hI hJ c hIJ hJI).symm.trans (horizStripShift Iset hI 1)).trans
      (imShiftEquiv hI hJ c hIJ hJI) = horizStripShift Jset hJ 1 := by
  ext w; change (w.1 + (c : ℂ) * I + (1 : ℂ)) - (c : ℂ) * I = w.1 + (1 : ℂ); ring

/-- Identification of `koenigsFun (Φ 1)` with `Complex.koenigsMap Φ` up to an additive constant. -/
theorem koenigsFun_eq_koenigsMap_add_const {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsNonEllipticSemigroup Φ) :
    ∃ c : ℂ, ∀ z : unitDisc,
      koenigsFun (semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one) z =
        Complex.koenigsMap Φ z.1 + c := by
  let φ := semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one
  let Iset := Complex.koenigsImRange (Complex.koenigsDomain Φ)
  obtain ⟨hIo, hIne, hIc⟩ : IsOpen Iset ∧ Iset.Nonempty ∧ Iset.OrdConnected :=
    hΦ.isKoenigsDomain_koenigsDomain.1.isOpen_and_ordConnected_koenigsImRange
  let h : unitDisc → horizStripOpen Iset hIo := fun z ↦
    ⟨Complex.koenigsMap Φ z.1, ⟨Complex.koenigsMap Φ z.1, ⟨z.1, z.2, rfl⟩, rfl⟩⟩
  have hM : IsHolomorphicModel φ (horizStripOpen Iset hIo) h (horizStripShift Iset hIo 1) :=
    isHolomorphicModel_semigroup_koenigsMap hΦ
  have h0 : (h ⟨0, zero_mem_unitDisc⟩ : ℂ) = 0 := Complex.koenigsMap_zero Φ
  rcases open_isOrdConnected_eq hIo hIc hIne with hI_eq | hI_eq | hI_eq | hI_eq
  · set a := sInf Iset; set b := sSup Iset
    have h0_mem : (0 : ℝ) ∈ Ioo a b := by
      have hm : (h ⟨0, zero_mem_unitDisc⟩ : ℂ).im ∈ Iset := (h ⟨0, zero_mem_unitDisc⟩).2
      rwa [h0, Complex.zero_im, hI_eq] at hm
    let e : horizStripOpen Iset hIo ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen (Ioo a b) isOpen_Ioo :=
      opensBiholomorph (f := _root_.id) (g := _root_.id) differentiableOn_id differentiableOn_id
        (fun w (hw : w.im ∈ Iset) ↦ by change w.im ∈ Ioo a b; rwa [← hI_eq])
        (fun w (hw : w.im ∈ Ioo a b) ↦ by change w.im ∈ Iset; rwa [hI_eq])
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hα : (e.symm.trans (horizStripShift Iset hIo 1)).trans e =
        horizStripShift (Ioo a b) isOpen_Ioo 1 := by ext w; rfl
    have heq := (koenigsFun_eq_of_normalized_model_horizStrip (h0_mem.1.trans h0_mem.2)
      (hα ▸ hM.transfer e) h0).2.2
    exact ⟨0, fun z ↦ by rw [add_zero]; exact heq z⟩
  · set a := sInf Iset
    let e := imShiftEquiv hIo isOpen_Ioi a
      (fun y hy ↦ by rw [hI_eq] at hy; exact sub_pos.mpr hy)
      (fun y (hy : 0 < y) ↦ by rw [hI_eq]; exact lt_add_of_pos_left a hy)
    have heq := (koenigsFun_eq_of_normalized_model_upperHalfPlane
      (imShiftEquiv_conj hIo isOpen_Ioi a _ _ ▸ hM.transfer e)
      (by change ((h ⟨0, zero_mem_unitDisc⟩ : ℂ) - (a : ℂ) * I).re = 0; rw [h0]; simp)).2
    exact ⟨-(a : ℂ) * I, fun z ↦ (heq z).trans
      (by change Complex.koenigsMap Φ z.1 - (a : ℂ) * I = _; ring)⟩
  · set b := sSup Iset
    let e := imShiftEquiv hIo isOpen_Iio b
      (fun y hy ↦ by rw [hI_eq] at hy; exact sub_neg.mpr hy)
      (fun y (hy : y < 0) ↦ by rw [hI_eq]; change y + b < b; linarith)
    have heq := (koenigsFun_eq_of_normalized_model_lowerHalfPlane
      (imShiftEquiv_conj hIo isOpen_Iio b _ _ ▸ hM.transfer e)
      (by change ((h ⟨0, zero_mem_unitDisc⟩ : ℂ) - (b : ℂ) * I).re = 0; rw [h0]; simp)).2
    exact ⟨-(b : ℂ) * I, fun z ↦ (heq z).trans
      (by change Complex.koenigsMap Φ z.1 - (b : ℂ) * I = _; ring)⟩
  · let e : horizStripOpen Iset hIo ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ :=
      { toFun := Subtype.val, invFun := fun w ↦ ⟨w, by change w.im ∈ Iset; rw [hI_eq]; trivial⟩,
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl,
        contMDiff_toFun := contMDiff_subtype_val (n := ω) (U := horizStripOpen Iset hIo),
        contMDiff_invFun := (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp contMDiff_id }
    have hα : (e.symm.trans (horizStripShift Iset hIo 1)).trans e =
        complexShiftBiholomorph 1 := by
      ext w; change (horizStripShift Iset hIo 1 (e.symm w) : ℂ) = complexShiftBiholomorph 1 w
      rw [horizStripShift_apply, complexShiftBiholomorph_apply, Complex.ofReal_one]; rfl
    have heq := koenigsFun_eq_of_normalized_model_complex_parabolic (hα ▸ hM.transfer e) h0
    exact ⟨0, fun z ↦ by rw [add_zero]; exact heq z⟩

/-- **Equation `\eqref{EQ_Abel-eq-for-semigroup}`**: `koenigsFun (Φ 1)` intertwines `Φ t` (`t ≥ 0`)
with translation by `t`. -/
theorem koenigsFun_semigroup_intertwine {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsNonEllipticSemigroup Φ) {t : ℝ} (ht : 0 ≤ t) (z : unitDisc) :
    koenigsFun (semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one)
        (semigroupSelfMap hΦ.isHolomorphicSemigroup ht z) =
      koenigsFun (semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one) z + (t : ℂ) := by
  obtain ⟨c, hc⟩ := koenigsFun_eq_koenigsMap_add_const hΦ
  have hflow := (Complex.isKoenigsMap_iff.mp hΦ.isKoenigsMap_koenigsMap.1).2.2 t ht z.1 z.2
  rw [hc (semigroupSelfMap hΦ.isHolomorphicSemigroup ht z), hc z, coe_semigroupSelfMap, hflow]
  ring

/-- **Corollary `\label{CR_uniquesemigroup}`** (in `UnivalentSelfMap unitDisc`). -/
theorem semigroupSelfMap_eq_of_one_eq {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {Φ₁ Φ₂ : ℝ → ℂ → ℂ}
    (hΦ₁ : Complex.IsHolomorphicSemigroup Φ₁) (hΦ₂ : Complex.IsHolomorphicSemigroup Φ₂)
    (hone₁ : semigroupSelfMap hΦ₁ zero_le_one = φ)
    (hone₂ : semigroupSelfMap hΦ₂ zero_le_one = φ) {t : ℝ} (ht : 0 ≤ t) :
    semigroupSelfMap hΦ₁ ht = semigroupSelfMap hΦ₂ ht := by
  have hne₁ := isNonEllipticSemigroup_of_isNonElliptic_one hΦ₁ (hone₁ ▸ hφ)
  have hne₂ := isNonEllipticSemigroup_of_isNonElliptic_one hΦ₂ (hone₂ ▸ hφ)
  ext z; refine congrArg Subtype.val (koenigsFun_injective φ ?_)
  have h1 := koenigsFun_semigroup_intertwine hne₁ ht z
  have h2 := koenigsFun_semigroup_intertwine hne₂ ht z
  rw [hone₁] at h1; rw [hone₂] at h2; exact h1.trans h2.symm

/-- **Corollary `\label{CR_uniquesemigroup}`**: at most one continuous semigroup embeds `φ`. -/
theorem eqOn_semigroup_of_one_eq {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {Φ₁ Φ₂ : ℝ → ℂ → ℂ}
    (hΦ₁ : Complex.IsHolomorphicSemigroup Φ₁) (hΦ₂ : Complex.IsHolomorphicSemigroup Φ₂)
    (hone₁ : semigroupSelfMap hΦ₁ zero_le_one = φ)
    (hone₂ : semigroupSelfMap hΦ₂ zero_le_one = φ) {t : ℝ} (ht : 0 ≤ t) :
    EqOn (Φ₁ t) (Φ₂ t) unitDisc := fun z hz ↦ by
  simpa [coe_semigroupSelfMap] using congrArg Subtype.val
    (DFunLike.congr_fun (semigroupSelfMap_eq_of_one_eq hφ hΦ₁ hΦ₂ hone₁ hone₂ ht) ⟨z, hz⟩)

end CanonicalAbelEquation

/-! ### Starlike Domains at Infinity and Embeddability Criteria (`RM_emb-ty_via_K-dom`) -/

section StarlikeAndEmbeddability

/-- A planar domain `Ω ⊆ ℂ` is **starlike at infinity** if `Ω + t ⊆ Ω` for every `t ≥ 0`
(`\eqref{EQ_starlike-at-infty}`). -/
@[expose] def IsStarlikeAtInfty (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω ∧ ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω

lemma isStarlikeAtInfty_def (Ω : Set ℂ) : IsStarlikeAtInfty Ω ↔
    IsOpen Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω ∧ ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω :=
  Iff.rfl

@[simp, grind =]
lemma isStarlikeAtInfty_iff {Ω : Set ℂ} : IsStarlikeAtInfty Ω ↔
    IsOpen Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω ∧ ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω :=
  Iff.rfl

lemma IsStarlikeAtInfty.isOpen {Ω : Set ℂ} (h : IsStarlikeAtInfty Ω) : IsOpen Ω := h.1
lemma IsStarlikeAtInfty.nonempty {Ω : Set ℂ} (h : IsStarlikeAtInfty Ω) : Ω.Nonempty := h.2.1
lemma IsStarlikeAtInfty.isPreconnected {Ω : Set ℂ} (h : IsStarlikeAtInfty Ω) :
    IsPreconnected Ω := h.2.2.1
lemma IsStarlikeAtInfty.isConnected {Ω : Set ℂ} (h : IsStarlikeAtInfty Ω) : IsConnected Ω :=
  ⟨h.nonempty, h.isPreconnected⟩
lemma IsStarlikeAtInfty.add_real_mem {Ω : Set ℂ} (h : IsStarlikeAtInfty Ω) {w : ℂ}
    (hw : w ∈ Ω) {t : ℝ} (ht : 0 ≤ t) : w + (t : ℂ) ∈ Ω := h.2.2.2 w hw t ht

/-- Every domain starlike at infinity is simply connected. -/
theorem IsStarlikeAtInfty.isSimplyConnected {Ω : Set ℂ} (hΩ : IsStarlikeAtInfty Ω) :
    IsSimplyConnected Ω := by
  refine TauCeti.isSimplyConnected_of_filledHull_subset hΩ.isOpen hΩ.isConnected fun z hz ↦ ?_
  by_contra hzΩ
  have hR_compl : (fun t : ℝ ↦ z - (t : ℂ)) '' Ici 0 ⊆ Ωᶜ := fun _ ⟨t, ht, h⟩ hm ↦ by
    rw [← h] at hm; exact hzΩ (by simpa using hΩ.add_real_mem hm ht)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ((TauCeti.mem_filledHull_iff.mp hz).subset
    ((isPreconnected_Ici.image _ (continuous_const.sub
      Complex.continuous_ofReal).continuousOn).subset_connectedComponentIn
      ⟨0, le_rfl, by simp⟩ hR_compl))
  set t₀ : ℝ := max (C + ‖z‖ + 1) 0
  have hle := hC (z - (t₀ : ℂ)) ⟨t₀, le_max_right _ _, rfl⟩
  have hge : t₀ - ‖z‖ ≤ ‖z - (t₀ : ℂ)‖ := by
    have := norm_sub_norm_le (t₀ : ℂ) z
    rwa [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)] at this
  linarith [le_max_left (C + ‖z‖ + 1) 0]

private lemma image_discToComplexFun_eq_range (f : unitDisc → ℂ) :
    discToComplexFun f '' unitDisc = Set.range f := by
  ext w
  exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨⟨z, hz⟩, (discToComplexFun_apply_of_mem _ hz).symm.trans hw⟩,
    fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz ▸ discToComplexFun_apply _ z⟩⟩

/-- The Koenigs domain `koenigsDom φ` is always a proper subset of `ℂ`. -/
theorem koenigsDom_ne_univ (φ : UnivalentSelfMap unitDisc) : koenigsDom φ ≠ univ := by
  intro huniv
  have himg : discToComplexFun (koenigsFun φ) '' unitDisc = univ :=
    (image_discToComplexFun_eq_range (koenigsFun φ)).trans (koenigsDom_def φ ▸ huniv)
  let ψ := Function.invFunOn (discToComplexFun (koenigsFun φ)) unitDisc
  have hψ_diff : Differentiable ℂ ψ := differentiableOn_univ.mp <| himg ▸
    (differentiableOn_discToComplexFun_koenigsFun φ).invFunOn isOpen_unitDisc
      (injOn_discToComplexFun_koenigsFun φ)
  have hψ_bdd : IsBounded (Set.range ψ) := isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨w, rfl⟩
    exact (mem_unitDisc_iff.mp (Function.invFunOn_mem (show w ∈ _ from himg ▸ mem_univ w))).le⟩
  have hc := hψ_diff.apply_eq_apply_of_bounded hψ_bdd
    (discToComplexFun (koenigsFun φ) 0) (discToComplexFun (koenigsFun φ) (1 / 2))
  dsimp only [ψ] at hc
  rw [(injOn_discToComplexFun_koenigsFun φ).leftInvOn_invFunOn zero_mem_unitDisc,
    (injOn_discToComplexFun_koenigsFun φ).leftInvOn_invFunOn
      (by rw [mem_unitDisc_iff]; norm_num)] at hc
  norm_num at hc

/-- Direct semigroup construction from a univalent solution `g` to `g (φ z) = g z + 1` with
forward-translation-invariant range. -/
theorem exists_semigroup_of_univalent_abel_starlike {φ : UnivalentSelfMap unitDisc}
    {g : unitDisc → ℂ} (hg_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg_inj : Function.Injective g)
    (hg_abel : ∀ z : unitDisc, g (φ z) = g z + 1)
    (hg_star : ∀ w ∈ Set.range g, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Set.range g) :
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
      semigroupSelfMap hΦ zero_le_one = φ ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ z : unitDisc,
        Φ t z = Function.invFunOn (discToComplexFun g) unitDisc (g z + (t : ℂ)) := by
  let gc := discToComplexFun g; let Ω := Set.range g; let ginv := Function.invFunOn gc unitDisc
  have hgc_diff := differentiableOn_discToComplexFun_of_mdifferentiable hg_diff
  have hgc_inj : InjOn gc unitDisc := fun z₁ hz₁ z₂ hz₂ hEq ↦ congrArg Subtype.val (hg_inj (by
    simpa only [gc, discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂]
      using hEq))
  have himg : gc '' unitDisc = Ω := image_discToComplexFun_eq_range g
  have hΩ_open : IsOpen Ω :=
    himg ▸ TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_unitDisc hgc_diff hgc_inj
  have hginv_diff : DifferentiableOn ℂ ginv Ω := himg ▸ hgc_diff.invFunOn isOpen_unitDisc hgc_inj
  have hmem_img : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → ∀ {t : ℝ}, 0 ≤ t →
      gc z + (t : ℂ) ∈ gc '' unitDisc := fun {z} hz {t} ht ↦
    himg ▸ hg_star (gc z) ⟨⟨z, hz⟩, (discToComplexFun_apply_of_mem g hz).symm⟩ t ht
  let Φ : ℝ → ℂ → ℂ := fun t z ↦ ginv (gc z + (t : ℂ))
  have hΦ_flow : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ ball (0 : ℂ) 1, gc (Φ t z) = gc z + (t : ℂ) :=
    fun t ht z hz ↦ Function.invFunOn_eq (hmem_img hz ht)
  have hΦ_unif : TendstoLocallyUniformlyOn Φ id (𝓝[≥] 0) (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_cpt
    have hK_img := hK_cpt.image_of_continuousOn (hgc_diff.continuousOn.mono hK_sub)
    obtain ⟨δ, hδ, hthick⟩ :=
      hK_img.exists_thickening_subset_open hΩ_open (himg ▸ image_mono hK_sub)
    have hginv_uc : UniformContinuousOn ginv (Metric.cthickening (δ / 2) (gc '' K)) :=
      hK_img.cthickening.uniformContinuousOn_of_continuous (hginv_diff.continuousOn.mono
        ((Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hthick))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hginv_uc ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hη_pos (half_pos hδ))),
      self_mem_nhdsWithin] with t ht_ball ht0 z hzK
    have ht_abs : |t| < min η (δ / 2) := by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
    rw [abs_of_nonneg ht0] at ht_abs
    rw [show id z = ginv (gc z) from (hgc_inj.leftInvOn_invFunOn (hK_sub hzK)).symm]
    exact hη (gc z) (Metric.self_subset_cthickening _ (mem_image_of_mem gc hzK)) (gc z + (t : ℂ))
      (Metric.mem_cthickening_of_dist_le _ (gc z) _ _ (mem_image_of_mem gc hzK) (by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0]
        exact (ht_abs.trans_le (min_le_right _ _)).le))
      (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ht0]; exact ht_abs.trans_le (min_le_left _ _))
  have hΦ : Complex.IsHolomorphicSemigroup Φ := Complex.isHolomorphicSemigroup_iff.mpr
    ⟨fun t ht ↦ ⟨hginv_diff.comp (hgc_diff.add (differentiableOn_const _))
        fun z hz ↦ himg ▸ hmem_img hz ht, fun z hz ↦ Function.invFunOn_mem (hmem_img hz ht)⟩,
      fun z hz ↦ by
        change ginv (gc z + ((0 : ℝ) : ℂ)) = z
        rw [Complex.ofReal_zero, add_zero]; exact hgc_inj.leftInvOn_invFunOn hz,
      fun t ht s hs z hz ↦ by
        dsimp only [Φ, Function.comp_apply]; rw [hΦ_flow s hs z hz, Complex.ofReal_add]
        congr 1; ring,
      hΦ_unif⟩
  refine ⟨Φ, hΦ, UnivalentMap.ext fun z ↦ Subtype.ext ?_,
    fun t _ z ↦ by simp [Φ, ginv, gc, discToComplexFun_apply]⟩
  rw [coe_semigroupSelfMap]; change ginv (gc z.1 + ((1 : ℝ) : ℂ)) = (φ z : ℂ)
  rw [Complex.ofReal_one, show gc z.1 = g z from discToComplexFun_apply g z, ← hg_abel z,
    ← discToComplexFun_apply g (φ z)]
  exact hgc_inj.leftInvOn_invFunOn (φ z).2

/-- **Remark `\label{RM_emb-ty_via_K-dom}`**: a non-elliptic `φ` is embeddable iff `koenigsDom φ`
is invariant under `w ↦ w + t` for all `t ≥ 0`. -/
theorem isEmbeddable_iff_starlike_koenigsDom {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    IsEmbeddable φ ↔ ∀ w ∈ koenigsDom φ, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ koenigsDom φ := by
  refine ⟨?_, fun hstar ↦ ?_⟩
  · rintro ⟨Φ, hΦ, hone⟩ _ ⟨z, rfl⟩ t ht
    have hne := isNonEllipticSemigroup_of_isNonElliptic_one hΦ (hone ▸ hφ)
    have hint := koenigsFun_semigroup_intertwine hne ht z
    rw [hone] at hint; exact ⟨semigroupSelfMap hne.isHolomorphicSemigroup ht z, hint⟩
  · obtain ⟨Φ, hΦ, hone, _⟩ := exists_semigroup_of_univalent_abel_starlike
      (koenigsFun_mdifferentiable φ) (koenigsFun_injective φ)
      (koenigsFun_intertwine_of_isNonElliptic hφ) hstar
    exact ⟨Φ, hΦ, hone⟩

/-- Embeddability of a non-elliptic `φ` expressed via `IsStarlikeAtInfty (koenigsDom φ)`. -/
theorem isEmbeddable_iff_isStarlikeAtInfty_koenigsDom {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    IsEmbeddable φ ↔ IsStarlikeAtInfty (koenigsDom φ) := by
  rw [isEmbeddable_iff_starlike_koenigsDom hφ, isStarlikeAtInfty_iff]
  exact ⟨fun h ↦ ⟨isOpen_koenigsDom φ, koenigsDom_nonempty φ,
    (isSimplyConnected_koenigsDom φ).isPathConnected.isConnected.isPreconnected, h⟩, (·.2.2.2)⟩

/-- **Remark `\label{RM_emb-ty_via_K-dom}` (Goryainov et al. criterion)**: a non-elliptic `φ` is
embeddable iff Abel's equation admits a univalent solution with forward-shift-invariant range. -/
theorem isEmbeddable_iff_exists_univalent_abel_starlike {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    IsEmbeddable φ ↔
      ∃ g : unitDisc → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ Function.Injective g ∧
        (∀ z : unitDisc, g (φ z) = g z + 1) ∧
        (∀ w ∈ Set.range g, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Set.range g) := by
  refine ⟨fun hemb ↦ ⟨koenigsFun φ, koenigsFun_mdifferentiable φ, koenigsFun_injective φ,
      koenigsFun_intertwine_of_isNonElliptic hφ, (isEmbeddable_iff_starlike_koenigsDom hφ).mp hemb⟩,
    fun ⟨g, hd, hi, ha, hs⟩ ↦ ?_⟩
  obtain ⟨Φ, hΦ, hone, _⟩ := exists_semigroup_of_univalent_abel_starlike hd hi ha hs
  exact ⟨Φ, hΦ, hone⟩

/-- Every proper domain `Ω ≠ univ` starlike at infinity is a `Complex.IsKoenigsDomain`. -/
lemma IsStarlikeAtInfty.isKoenigsDomain {Ω : Set ℂ} (hΩ : IsStarlikeAtInfty Ω)
    (hΩ_ne : Ω ≠ univ) : Complex.IsKoenigsDomain Ω :=
  Complex.isKoenigsDomain_iff.mpr
    ⟨hΩ.isOpen, hΩ.nonempty, hΩ.isSimplyConnected, hΩ_ne, fun _ hw _ ht ↦ hΩ.add_real_mem hw ht⟩

/-- Every proper domain `Ω ≠ univ` starlike at infinity is `h '' unitDisc` for a non-elliptic
semigroup `Φ`. -/
theorem IsStarlikeAtInfty.exists_semigroup_of_ne_univ {Ω : Set ℂ} (hΩ : IsStarlikeAtInfty Ω)
    (hΩ_ne : Ω ≠ univ) :
    ∃ (Φ : ℝ → ℂ → ℂ) (h : ℂ → ℂ),
      Complex.IsNonEllipticSemigroup Φ ∧ Complex.IsKoenigsMap Φ h ∧ h '' unitDisc = Ω :=
  (hΩ.isKoenigsDomain hΩ_ne).exists_semigroup

/-- Every proper domain `Ω ≠ univ` starlike at infinity agrees up to translation with
`koenigsDom (Φ 1)` of some non-elliptic semigroup `Φ`. -/
theorem IsStarlikeAtInfty.exists_semigroup_koenigsDom_translate {Ω : Set ℂ}
    (hΩ : IsStarlikeAtInfty Ω) (hΩ_ne : Ω ≠ univ) :
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsNonEllipticSemigroup Φ) (c : ℂ),
      koenigsDom (semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one) =
        (fun w : ℂ ↦ w + c) '' Ω := by
  obtain ⟨Φ, h, hΦ, hh, himg⟩ := hΩ.exists_semigroup_of_ne_univ hΩ_ne
  obtain ⟨c₁, hc₁⟩ := hh.exists_add_const_of_isNonEllipticSemigroup hΦ hΦ.isKoenigsMap_koenigsMap.1
  obtain ⟨c₂, hc₂⟩ := koenigsFun_eq_koenigsMap_add_const hΦ
  refine ⟨Φ, hΦ, c₁ + c₂, Set.ext fun w ↦ by
    simp only [koenigsDom_def, mem_range, mem_image, ← himg]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨h z.1, ⟨z.1, z.2, rfl⟩, by rw [← hz, hc₂ z, hc₁ z.1 z.2]; ring⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hw⟩ ↦ ⟨⟨z, hz⟩, by rw [← hw, hc₂ ⟨z, hz⟩, hc₁ z hz]; ring⟩⟩⟩

/-- Uniqueness up to disc automorphism conjugation when `h₁ '' unitDisc` and `h₂ '' unitDisc`
coincide up to translation. -/
theorem exists_isAutomorphism_conj_of_isKoenigsMap_translate
    {Φ₁ Φ₂ : ℝ → ℂ → ℂ} {h₁ h₂ : ℂ → ℂ} {c : ℂ}
    (hΦ₁ : Complex.IsNonEllipticSemigroup Φ₁) (hΦ₂ : Complex.IsNonEllipticSemigroup Φ₂)
    (hh₁ : Complex.IsKoenigsMap Φ₁ h₁) (hh₂ : Complex.IsKoenigsMap Φ₂ h₂)
    (htrans : (fun w : ℂ ↦ w + c) '' (h₁ '' unitDisc) = h₂ '' unitDisc) :
    ∃ ψ : UnivalentSelfMap unitDisc, ψ.IsAutomorphism ∧
      ∀ (t : ℝ) (ht : 0 ≤ t),
        ψ * semigroupSelfMap hΦ₁.isHolomorphicSemigroup ht =
          semigroupSelfMap hΦ₂.isHolomorphicSemigroup ht * ψ := by
  obtain ⟨hh₁_diff, hh₁_inj, hh₁_flow⟩ := Complex.isKoenigsMap_iff.mp hh₁
  obtain ⟨hh₂_diff, hh₂_inj, hh₂_flow⟩ := Complex.isKoenigsMap_iff.mp hh₂
  let ψf : ℂ → ℂ := fun z ↦ Function.invFunOn h₂ unitDisc (h₁ z + c)
  have hmem_h₂ : ∀ {z : ℂ}, z ∈ unitDisc → h₁ z + c ∈ h₂ '' unitDisc := fun {z} hz ↦
    htrans ▸ mem_image_of_mem _ (mem_image_of_mem h₁ hz)
  have hψf_maps : MapsTo ψf unitDisc unitDisc := fun _ hz ↦ Function.invFunOn_mem (hmem_h₂ hz)
  have hψf_diff : DifferentiableOn ℂ ψf unitDisc := (hh₂_diff.invFunOn isOpen_unitDisc hh₂_inj).comp
    (hh₁_diff.add (differentiableOn_const c)) fun _ hz ↦ hmem_h₂ hz
  have hψf_inj : InjOn ψf unitDisc := fun z₁ hz₁ z₂ hz₂ heq ↦ hh₁_inj hz₁ hz₂ (add_right_cancel
    (by simpa only [ψf, Function.invFunOn_eq (hmem_h₂ hz₁), Function.invFunOn_eq (hmem_h₂ hz₂)]
      using congrArg h₂ heq))
  refine ⟨UnivalentMap.mkOfMapsTo hψf_diff hψf_maps hψf_inj, fun w ↦ ?_, fun t ht ↦ ?_⟩
  · have hw_img : h₂ w.1 - c ∈ h₁ '' unitDisc := by
      obtain ⟨u, _, huw⟩ := htrans ▸ mem_image_of_mem h₂ w.2
      rwa [show h₂ w.1 - c = u by linear_combination -huw]
    refine ⟨⟨Function.invFunOn h₁ unitDisc (h₂ w.1 - c), Function.invFunOn_mem hw_img⟩,
      Subtype.ext (by
        change ψf (Function.invFunOn h₁ unitDisc (h₂ w.1 - c)) = w.1; dsimp only [ψf]
        rw [Function.invFunOn_eq hw_img, sub_add_cancel]; exact hh₂_inj.leftInvOn_invFunOn w.2)⟩
  · ext z
    have hLHS : Φ₁ t z.1 ∈ unitDisc := hΦ₁.isHolomorphicSemigroup.mapsTo ht z.2
    apply hh₂_inj (hψf_maps hLHS) (semigroupSelfMap hΦ₂.isHolomorphicSemigroup ht _).2
    change h₂ (ψf (Φ₁ t z.1)) = h₂ (Φ₂ t (ψf z.1))
    dsimp only [ψf]; rw [Function.invFunOn_eq (hmem_h₂ hLHS), hh₁_flow t ht z.1 z.2,
      hh₂_flow t ht _ (hψf_maps z.2), Function.invFunOn_eq (hmem_h₂ z.2)]; ring

/-- Uniqueness up to disc automorphism conjugation when `h₁ '' unitDisc = h₂ '' unitDisc`. -/
theorem exists_isAutomorphism_conj_of_isKoenigsMap_image_eq
    {Φ₁ Φ₂ : ℝ → ℂ → ℂ} {h₁ h₂ : ℂ → ℂ}
    (hΦ₁ : Complex.IsNonEllipticSemigroup Φ₁) (hΦ₂ : Complex.IsNonEllipticSemigroup Φ₂)
    (hh₁ : Complex.IsKoenigsMap Φ₁ h₁) (hh₂ : Complex.IsKoenigsMap Φ₂ h₂)
    (himg : h₁ '' unitDisc = h₂ '' unitDisc) :
    ∃ ψ : UnivalentSelfMap unitDisc, ψ.IsAutomorphism ∧
      ∀ (t : ℝ) (ht : 0 ≤ t),
        ψ * semigroupSelfMap hΦ₁.isHolomorphicSemigroup ht =
          semigroupSelfMap hΦ₂.isHolomorphicSemigroup ht * ψ :=
  exists_isAutomorphism_conj_of_isKoenigsMap_translate hΦ₁ hΦ₂ hh₁ hh₂ (c := 0) (by simpa)

/-- Uniqueness up to disc automorphism conjugation when `Complex.koenigsDomain Φ₁` and
`Complex.koenigsDomain Φ₂` coincide up to translation. -/
theorem exists_isAutomorphism_conj_of_koenigsDomain_translate
    {Φ₁ Φ₂ : ℝ → ℂ → ℂ} {c : ℂ}
    (hΦ₁ : Complex.IsNonEllipticSemigroup Φ₁) (hΦ₂ : Complex.IsNonEllipticSemigroup Φ₂)
    (htrans : (fun w : ℂ ↦ w + c) '' Complex.koenigsDomain Φ₁ = Complex.koenigsDomain Φ₂) :
    ∃ ψ : UnivalentSelfMap unitDisc, ψ.IsAutomorphism ∧
      ∀ (t : ℝ) (ht : 0 ≤ t),
        ψ * semigroupSelfMap hΦ₁.isHolomorphicSemigroup ht =
          semigroupSelfMap hΦ₂.isHolomorphicSemigroup ht * ψ :=
  exists_isAutomorphism_conj_of_isKoenigsMap_translate hΦ₁ hΦ₂
    hΦ₁.isKoenigsMap_koenigsMap.1 hΦ₂.isKoenigsMap_koenigsMap.1 htrans

private lemma isKoenigsMap_discToComplexFun_koenigsFun {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsNonEllipticSemigroup Φ) :
    let g := discToComplexFun (koenigsFun (semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one))
    Complex.IsKoenigsMap Φ g ∧
      g '' unitDisc = koenigsDom (semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one) := by
  let φ := semigroupSelfMap hΦ.isHolomorphicSemigroup zero_le_one
  refine ⟨Complex.isKoenigsMap_iff.mpr ⟨differentiableOn_discToComplexFun_koenigsFun φ,
    injOn_discToComplexFun_koenigsFun φ, fun t ht z hz ↦ ?_⟩,
    image_discToComplexFun_eq_range (koenigsFun φ)⟩
  rw [discToComplexFun_apply_of_mem _ (hΦ.isHolomorphicSemigroup.mapsTo ht hz),
    discToComplexFun_apply_of_mem _ hz]
  exact koenigsFun_semigroup_intertwine hΦ ht ⟨z, hz⟩

/-- Uniqueness up to disc automorphism conjugation when `koenigsDom (Φ₁ 1)` and `koenigsDom (Φ₂ 1)`
coincide up to translation. -/
theorem exists_isAutomorphism_conj_of_koenigsDom_translate
    {Φ₁ Φ₂ : ℝ → ℂ → ℂ} {c : ℂ}
    (hΦ₁ : Complex.IsNonEllipticSemigroup Φ₁) (hΦ₂ : Complex.IsNonEllipticSemigroup Φ₂)
    (htrans : (fun w : ℂ ↦ w + c) ''
        koenigsDom (semigroupSelfMap hΦ₁.isHolomorphicSemigroup zero_le_one) =
      koenigsDom (semigroupSelfMap hΦ₂.isHolomorphicSemigroup zero_le_one)) :
    ∃ ψ : UnivalentSelfMap unitDisc, ψ.IsAutomorphism ∧
      ∀ (t : ℝ) (ht : 0 ≤ t),
        ψ * semigroupSelfMap hΦ₁.isHolomorphicSemigroup ht =
          semigroupSelfMap hΦ₂.isHolomorphicSemigroup ht * ψ :=
  have ⟨hk₁, himg₁⟩ := isKoenigsMap_discToComplexFun_koenigsFun hΦ₁
  have ⟨hk₂, himg₂⟩ := isKoenigsMap_discToComplexFun_koenigsFun hΦ₂
  exists_isAutomorphism_conj_of_isKoenigsMap_translate hΦ₁ hΦ₂ hk₁ hk₂
    (by rwa [himg₁, himg₂])

end StarlikeAndEmbeddability

end Papers.arxiv_2311_04134

end
