module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2305_03163.AmalgamationClass

/-!
# Scheme Amalgamation Classes and the $\mathbb{Z}_3 \times \mathbb{Z}_3$ Counterexample

Formalization of the scheme-amalgamation criterion for symmetric involutive distance schemes and
the $\mathbb{Z}_3 \times \mathbb{Z}_3$ affine-lines example from Section 4 of Christian Bargetz,
Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces*
(`arXiv:2305.03163`, `main.tex`, lines 1057–1084) under standard
Lean axioms.

## Main declarations

- `SchemeClass`, `schemeClass_def`, `SchemeClass.t_eq`, `SchemeClass.isHereditary`,
  `SchemeClass.isIsoscelesFree`, `SchemeClass.classDistSet_eq`, `SchemeClass.hasAP_iff`:
  amalgamation classes $\mathcal{F}_{R, t}$ induced by symmetric involutive distance schemes.
- `affineLineDistVal`, `affineLineDistVal_injective`, `affineLineDistSet`,
  `zero_mem_affineLineDistSet`, `affineLineDistSet_subset`, `nonneg_of_mem_affineLineDistSet`,
  `affineLineEquiv`, `affineLineOp`, `affineLineScheme`, `affineLineDistSet_ncard`,
  `affineLineScheme_symm_le`, `affineLineScheme_invol_zero`, `not_affineLineScheme_coherence`,
  `not_hasAP_schemeClass_affineLine`: the $10$-distance scheme on $\mathbb{Z}_3 \times \mathbb{Z}_3$
  affine lines failing coherence and AP.

## Source correspondence

- `\label{thm:isosceles-free_amalgamation_class_corollary}` (`main.tex` lines 1057–1075):
  `SchemeClass`, `SchemeClass.isHereditary`, `SchemeClass.isIsoscelesFree`,
  `SchemeClass.classDistSet_eq`, `SchemeClass.hasAP_iff`.
- Affine-lines example (`main.tex` lines 1077–1084): `affineLineDistSet`, `affineLineScheme`,
  `not_affineLineScheme_coherence`, `not_hasAP_schemeClass_affineLine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

universe u

/-! ### Amalgamation criterion for symmetric involutive distance schemes -/

section SchemeClassSection

/-- The class $\mathcal{F}_{R, t}$ of finite metric spaces `A` with distances in `R` satisfying
`(t ⟨dist a b, _⟩ ⟨dist a c, _⟩ : ℝ) = dist b c` for all `a, b, c : A`. -/
def SchemeClass (R : Set ℝ) (t : R → R → R) (A : Type u) [MetricSpace A] : Prop :=
  Finite A ∧ distSet A ⊆ R ∧
    ∀ a b c : A, ∃ (ha : dist a b ∈ R) (hb : dist a c ∈ R),
      (t ⟨dist a b, ha⟩ ⟨dist a c, hb⟩ : ℝ) = dist b c

/-- Definitional expansion of `SchemeClass`. -/
theorem schemeClass_def (R : Set ℝ) (t : R → R → R) (A : Type u) [MetricSpace A] :
    SchemeClass R t A = (Finite A ∧ distSet A ⊆ R ∧
      ∀ a b c : A, ∃ (ha : dist a b ∈ R) (hb : dist a c ∈ R),
        (t ⟨dist a b, ha⟩ ⟨dist a c, hb⟩ : ℝ) = dist b c) := rfl

/-- Evaluation identity for any `A` in `SchemeClass R t`. -/
theorem SchemeClass.t_eq {R : Set ℝ} {t : R → R → R} {A : Type u} [MetricSpace A]
    (hA : SchemeClass R t A) (a b c : A) (ha : dist a b ∈ R) (hb : dist a c ∈ R) :
    (t ⟨dist a b, ha⟩ ⟨dist a c, hb⟩ : ℝ) = dist b c := by
  obtain ⟨_, _, h⟩ := hA.2.2 a b c; exact h

/-- For every `R` and `t`, `SchemeClass R t` is hereditary. -/
theorem SchemeClass.isHereditary (R : Set ℝ) (t : R → R → R) :
    IsHereditary (SchemeClass.{u} R t) := fun ⟨_, hB_d, hB_s⟩ ⟨e⟩ ↦
  ⟨Finite.of_injective e e.injective, fun _ hr ↦ let ⟨a, b, h⟩ := mem_distSet.mp hr
    hB_d (h ▸ e.dist_eq a b ▸ dist_mem_distSet (e a) (e b)), fun a b c ↦ by
    obtain ⟨ha, hb, h⟩ := hB_s (e a) (e b) (e c)
    refine ⟨e.dist_eq a b ▸ ha, e.dist_eq a c ▸ hb, ?_⟩
    calc (t ⟨dist a b, e.dist_eq a b ▸ ha⟩ ⟨dist a c, e.dist_eq a c ▸ hb⟩ : ℝ)
        = (t ⟨dist (e a) (e b), ha⟩ ⟨dist (e a) (e c), hb⟩ : ℝ) := by
          congr 1; exact congrArg₂ t (Subtype.ext (e.dist_eq a b).symm)
            (Subtype.ext (e.dist_eq a c).symm)
      _ = dist (e b) (e c) := h
      _ = dist b c := e.dist_eq b c⟩

private lemma scheme_zero_left {R : Set ℝ} {h0 : 0 ∈ R} {t : R → R → R}
    (ht1 : ∀ p q : R, t p q = t q p ∧ (t p q : ℝ) ≤ p + q)
    (ht2 : ∀ p q : R, t (t p q) q = p ∧ t p ⟨0, h0⟩ = p) (p : R) : t ⟨0, h0⟩ p = p :=
  (ht1 ⟨0, h0⟩ p).1.trans (ht2 p ⟨0, h0⟩).2

private lemma scheme_diag {R : Set ℝ} {h0 : 0 ∈ R} {t : R → R → R}
    (ht1 : ∀ p q : R, t p q = t q p ∧ (t p q : ℝ) ≤ p + q)
    (ht2 : ∀ p q : R, t (t p q) q = p ∧ t p ⟨0, h0⟩ = p) (p : R) : t p p = ⟨0, h0⟩ := by
  have h := (ht2 ⟨0, h0⟩ p).1; rwa [scheme_zero_left ht1 ht2 p] at h

private lemma scheme_isTriangle {R : Set ℝ} {h0 : 0 ∈ R} (hR : ∀ r ∈ R, 0 ≤ r) {t : R → R → R}
    (ht1 : ∀ p q : R, t p q = t q p ∧ (t p q : ℝ) ≤ p + q)
    (ht2 : ∀ p q : R, t (t p q) q = p ∧ t p ⟨0, h0⟩ = p) (p q : R) :
    IsTriangle (p : ℝ) q (t p q) := by
  have htp : (p : ℝ) ≤ (t p q : ℝ) + q :=
    calc (p : ℝ) = (t (t p q) q : ℝ) := congrArg Subtype.val (ht2 p q).1.symm
      _ ≤ (t p q : ℝ) + q := (ht1 (t p q) q).2
  have htq : (q : ℝ) ≤ (t p q : ℝ) + p :=
    calc (q : ℝ) = (t (t q p) p : ℝ) := congrArg Subtype.val (ht2 q p).1.symm
      _ = (t (t p q) p : ℝ) := by rw [(ht1 p q).1]
      _ ≤ (t p q : ℝ) + p := (ht1 (t p q) p).2
  exact ⟨hR p.1 p.2, hR q.1 q.2, hR (t p q).1 (t p q).2, by linarith, by linarith, (ht1 p q).2⟩

private lemma triangleSpace_schemeClass {R : Set ℝ} {h0 : 0 ∈ R} (hR : ∀ r ∈ R, 0 ≤ r)
    {t : R → R → R}
    (ht1 : ∀ p q : R, t p q = t q p ∧ (t p q : ℝ) ≤ p + q)
    (ht2 : ∀ p q : R, t (t p q) q = p ∧ t p ⟨0, h0⟩ = p) (p q : R) :
    SchemeClass.{u} R t (ULift.{u} (TriangleSpace (p : ℝ) q (t p q)
      (scheme_isTriangle hR ht1 ht2 p q))) := by
  let htri := scheme_isTriangle hR ht1 ht2 p q
  have h_mem : ∀ x y : ULift.{u} (TriangleSpace (p : ℝ) q (t p q) htri), dist x y ∈ R :=
    fun x y ↦ by
      change dist x.down y.down ∈ R
      rcases TriangleSpace.dist_mem x.down y.down with h | h | h | h <;> rw [h]
      exacts [h0, p.2, q.2, (t p q).2]
  refine ⟨inferInstance, fun r hr ↦ by obtain ⟨x, y, rfl⟩ := mem_distSet.mp hr; exact h_mem x y,
    fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ ⟨h_mem ⟨a⟩ ⟨b⟩, h_mem ⟨a⟩ ⟨c⟩, ?_⟩⟩
  have hinv_l : ∀ u v : R, t u (t u v) = v := fun u v ↦
    ((ht1 u (t u v)).1.trans (by rw [(ht1 u v).1])).trans (ht2 v u).1
  have h_zr : ∀ (x : R) (hz : (0 : ℝ) ∈ R), t x ⟨0, hz⟩ = x := fun x _ ↦ (ht2 x ⟨0, h0⟩).2
  have h_zl : ∀ (x : R) (hz : (0 : ℝ) ∈ R), t ⟨0, hz⟩ x = x := fun x _ ↦
    scheme_zero_left ht1 ht2 x
  have h_dg : ∀ x : R, t x x = ⟨0, h0⟩ := scheme_diag ht1 ht2
  change (t ⟨dist a b, _⟩ ⟨dist a c, _⟩ : ℝ) = dist b c
  rcases eq_or_ne a b with rfl | hab
  · simp only [dist_self]; exact congrArg Subtype.val (h_zl _ _)
  · rcases eq_or_ne a c with rfl | hac
    · simp only [dist_self, dist_comm b a]; exact congrArg Subtype.val (h_zr _ _)
    · rcases eq_or_ne b c with rfl | hbc
      · simp only [dist_self]
        exact congrArg Subtype.val ((congrArg (t _) (Subtype.ext rfl)).trans (h_dg _))
      · rcases TriangleSpace.eq_ptA_or_ptB_or_ptC a with rfl | rfl | rfl <;>
          rcases TriangleSpace.eq_ptA_or_ptB_or_ptC b with rfl | rfl | rfl <;>
          rcases TriangleSpace.eq_ptA_or_ptB_or_ptC c with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
          | first
            | (simp only [dist_comm (TriangleSpace.ptB htri) (TriangleSpace.ptA htri),
                dist_comm (TriangleSpace.ptC htri) (TriangleSpace.ptA htri),
                dist_comm (TriangleSpace.ptC htri) (TriangleSpace.ptB htri),
                TriangleSpace.dist_ptA_ptB, TriangleSpace.dist_ptA_ptC, TriangleSpace.dist_ptB_ptC,
                Subtype.coe_eta]; done)
            | (simp only [dist_comm (TriangleSpace.ptB htri) (TriangleSpace.ptA htri),
                dist_comm (TriangleSpace.ptC htri) (TriangleSpace.ptA htri),
                dist_comm (TriangleSpace.ptC htri) (TriangleSpace.ptB htri),
                TriangleSpace.dist_ptA_ptB, TriangleSpace.dist_ptA_ptC, TriangleSpace.dist_ptB_ptC,
                Subtype.coe_eta]
               exact congrArg Subtype.val (by
                 first
                 | exact (ht1 q p).1 | exact hinv_l p q
                 | exact (ht1 (t p q) p).1.trans (hinv_l p q)
                 | exact (ht1 q (t p q)).1.trans (ht2 p q).1 | exact (ht2 p q).1))

/-- Every metric space in `SchemeClass R t` is isosceles-free. -/
theorem SchemeClass.isIsoscelesFree {R : Set ℝ} {h0 : 0 ∈ R} {t : R → R → R}
    (ht1 : ∀ p q : R, t p q = t q p ∧ (t p q : ℝ) ≤ p + q)
    (ht2 : ∀ p q : R, t (t p q) q = p ∧ t p ⟨0, h0⟩ = p)
    (A : Type u) [MetricSpace A] (hA : SchemeClass R t A) :
    IsIsoscelesFree A := ⟨fun {a b c} hd ↦ by
  obtain ⟨ha, hb, h⟩ := hA.2.2 a b c
  exact dist_eq_zero.mp (by rw [← h, show (⟨dist a b, ha⟩ : R) = ⟨dist a c, hb⟩ from
    Subtype.ext hd, scheme_diag ht1 ht2])⟩

/-- The distance set of `SchemeClass R t` equals `R`. -/
theorem SchemeClass.classDistSet_eq {R : Set ℝ} {h0 : 0 ∈ R} (hR : ∀ r ∈ R, 0 ≤ r)
    {t : R → R → R}
    (ht1 : ∀ p q : R, t p q = t q p ∧ (t p q : ℝ) ≤ p + q)
    (ht2 : ∀ p q : R, t (t p q) q = p ∧ t p ⟨0, h0⟩ = p) :
    classDistSet (SchemeClass.{u} R t) = R := by
  ext r; rw [mem_classDistSet]
  refine ⟨fun ⟨_, _, hA, hr⟩ ↦ hA.2.1 hr, fun hr ↦
    ⟨_, inferInstance, triangleSpace_schemeClass hR ht1 ht2 ⟨r, hr⟩ ⟨0, h0⟩, mem_distSet.mpr
      ⟨⟨TriangleSpace.ptA _⟩, ⟨TriangleSpace.ptB _⟩, TriangleSpace.dist_ptA_ptB _⟩⟩⟩

/-- `SchemeClass R t` has the amalgamation property iff `t` satisfies the four-term coherence
condition `t p q = t p' q' → t p p' = t q q'`. -/
theorem SchemeClass.hasAP_iff {R : Set ℝ} {h0 : 0 ∈ R} (hR : ∀ r ∈ R, 0 ≤ r)
    {t : R → R → R}
    (ht1 : ∀ p q : R, t p q = t q p ∧ (t p q : ℝ) ≤ p + q)
    (ht2 : ∀ p q : R, t (t p q) q = p ∧ t p ⟨0, h0⟩ = p) :
    HasAP (SchemeClass.{u} R t) ↔ ∀ p q p' q' : R, t p q = t p' q' → t p p' = t q q' := by
  let F := SchemeClass.{u} R t
  have hF_fin : ∀ (A : Type u) [MetricSpace A], F A → Finite A := fun _ _ h ↦ h.1
  have hF_ne : ∃ (A : Type u) (_ : MetricSpace A), F A :=
    ⟨_, inferInstance, triangleSpace_schemeClass hR ht1 ht2 ⟨0, h0⟩ ⟨0, h0⟩⟩
  have hF_iso : ∀ (A : Type u) [MetricSpace A], F A → IsIsoscelesFree A :=
    SchemeClass.isIsoscelesFree ht1 ht2
  have hF_dist : classDistSet F = R := SchemeClass.classDistSet_eq hR ht1 ht2
  have hF_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q := by
    intro p q hp hq; rw [hF_dist] at hp hq
    refine ⟨_, inferInstance, triangleSpace_schemeClass hR ht1 ht2 ⟨p, hp⟩ ⟨q, hq⟩,
      ⟨TriangleSpace.ptA _⟩, ⟨TriangleSpace.ptB _⟩, ⟨TriangleSpace.ptC _⟩,
      TriangleSpace.dist_ptA_ptB _, TriangleSpace.dist_ptA_ptC _⟩
  have htfae := (isoscelesFree_amalgamation_class.{u, 0, 0} F hF_fin hF_ne hF_pair).1
  constructor
  · intro hAP
    have h1 : ∃ Fbar : ∀ (A : Type u) [MetricSpace A], Prop,
        (∀ (A : Type u) [MetricSpace A], F A → Fbar A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar A → Finite A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A) ∧
        IsHereditary Fbar ∧ HasAP Fbar ∧ classDistSet Fbar = classDistSet F :=
      ⟨F, fun _ _ h ↦ h, hF_fin, hF_iso, SchemeClass.isHereditary R t, hAP, rfl⟩
    obtain ⟨t', ht', hcoh'⟩ := (htfae.out 1 2).mp h1
    have ht_eq : ∀ p q : R,
        (t' ⟨p.1, hF_dist.symm ▸ p.2⟩ ⟨q.1, hF_dist.symm ▸ q.2⟩ : ℝ) = (t p q : ℝ) := by
      intro p q
      let T := ULift.{u} (TriangleSpace (p : ℝ) q (t p q) (scheme_isTriangle hR ht1 ht2 p q))
      exact congrArg Subtype.val ((ht' ⟨p.1, hF_dist.symm ▸ p.2⟩ ⟨q.1, hF_dist.symm ▸ q.2⟩).2
        ⟨(t p q).1, hF_dist.symm ▸ (t p q).2⟩ (scheme_isTriangle hR ht1 ht2 p q)
        ⟨T, inferInstance, triangleSpace_schemeClass hR ht1 ht2 p q,
          ⟨TriangleSpace.embedOfDist (scheme_isTriangle hR ht1 ht2 p q)
            (a := ⟨TriangleSpace.ptA _⟩) (b := ⟨TriangleSpace.ptB _⟩)
            (c := ⟨TriangleSpace.ptC _⟩) (TriangleSpace.dist_ptA_ptB _)
            (TriangleSpace.dist_ptA_ptC _) (TriangleSpace.dist_ptB_ptC _)⟩⟩).symm
    intro p q p' q' hpq
    have hpq' : t' ⟨p.1, hF_dist.symm ▸ p.2⟩ ⟨q.1, hF_dist.symm ▸ q.2⟩ =
        t' ⟨p'.1, hF_dist.symm ▸ p'.2⟩ ⟨q'.1, hF_dist.symm ▸ q'.2⟩ :=
      Subtype.ext (by rw [ht_eq p q, ht_eq p' q', hpq])
    have hpp' := congrArg Subtype.val (hcoh' _ _ _ _ hpq')
    rw [ht_eq p p', ht_eq q q'] at hpp'; exact Subtype.ext hpp'
  · intro hcoh
    let t' : classDistSet F → classDistSet F → classDistSet F := fun p q ↦
      ⟨(t ⟨p.1, hF_dist ▸ p.2⟩ ⟨q.1, hF_dist ▸ q.2⟩).1,
        Eq.mpr (congrArg (fun S ↦ (t ⟨p.1, hF_dist ▸ p.2⟩ ⟨q.1, hF_dist ▸ q.2⟩).1 ∈ S) hF_dist)
          (t ⟨p.1, hF_dist ▸ p.2⟩ ⟨q.1, hF_dist ▸ q.2⟩).2⟩
    have h2 : ∃ t'' : classDistSet F → classDistSet F → classDistSet F,
        (∀ p q : classDistSet F,
          (∃ h : IsTriangle (p : ℝ) q (t'' p q),
            ∃ (A : Type u) (_ : MetricSpace A), F A ∧
              Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t'' p q) h) A)) ∧
          ∀ r : classDistSet F, ∀ h : IsTriangle (p : ℝ) q r,
            (∃ (A : Type u) (_ : MetricSpace A), F A ∧
              Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q r h) A)) → r = t'' p q) ∧
        (∀ p q p' q' : classDistSet F, t'' p q = t'' p' q' → t'' p p' = t'' q q') := by
      refine ⟨t', fun p q ↦ ⟨?_, ?_⟩, ?_⟩
      · have htri_pq : IsTriangle (p : ℝ) q (t' p q) :=
          scheme_isTriangle hR ht1 ht2 ⟨p.1, hF_dist ▸ p.2⟩ ⟨q.1, hF_dist ▸ q.2⟩
        let T := ULift.{u} (TriangleSpace (p : ℝ) q (t' p q) htri_pq)
        refine ⟨htri_pq, T, inferInstance,
          triangleSpace_schemeClass hR ht1 ht2 ⟨p.1, hF_dist ▸ p.2⟩ ⟨q.1, hF_dist ▸ q.2⟩,
          ⟨TriangleSpace.embedOfDist htri_pq (a := ⟨TriangleSpace.ptA _⟩)
            (b := ⟨TriangleSpace.ptB _⟩) (c := ⟨TriangleSpace.ptC _⟩)
            (TriangleSpace.dist_ptA_ptB _) (TriangleSpace.dist_ptA_ptC _)
            (TriangleSpace.dist_ptB_ptC _)⟩⟩
      · intro r hr h_emb
        obtain ⟨A, _, hA, ⟨e⟩⟩ := h_emb
        have hd1 : dist (e (TriangleSpace.ptA hr)) (e (TriangleSpace.ptB hr)) = p.1 :=
          (e.dist_eq _ _).trans (TriangleSpace.dist_ptA_ptB hr)
        have hd2 : dist (e (TriangleSpace.ptA hr)) (e (TriangleSpace.ptC hr)) = q.1 :=
          (e.dist_eq _ _).trans (TriangleSpace.dist_ptA_ptC hr)
        have hd3 : dist (e (TriangleSpace.ptB hr)) (e (TriangleSpace.ptC hr)) = r.1 :=
          (e.dist_eq _ _).trans (TriangleSpace.dist_ptB_ptC hr)
        have h_abc := hA.t_eq (e (TriangleSpace.ptA hr)) (e (TriangleSpace.ptB hr))
          (e (TriangleSpace.ptC hr)) (hd1.symm ▸ hF_dist ▸ p.2) (hd2.symm ▸ hF_dist ▸ q.2)
        have hp_eq : (⟨dist (e (TriangleSpace.ptA hr)) (e (TriangleSpace.ptB hr)),
            hd1.symm ▸ hF_dist ▸ p.2⟩ : R) = ⟨p.1, hF_dist ▸ p.2⟩ := Subtype.ext hd1
        have hq_eq : (⟨dist (e (TriangleSpace.ptA hr)) (e (TriangleSpace.ptC hr)),
            hd2.symm ▸ hF_dist ▸ q.2⟩ : R) = ⟨q.1, hF_dist ▸ q.2⟩ := Subtype.ext hd2
        rw [hp_eq, hq_eq, hd3] at h_abc; exact Subtype.ext h_abc.symm
      · intro p q p' q' hpq
        dsimp only [t'] at hpq ⊢
        exact Subtype.ext (congrArg (Subtype.val : R → ℝ) (hcoh _ _ _ _
          (Subtype.ext (congrArg (Subtype.val : classDistSet F → ℝ) hpq))))
    obtain ⟨Fbar, h_ext, h_fin_bar, h_iso, h_hered, h_ap, h_dist⟩ := (htfae.out 2 1).mp h2
    have h_eq : Fbar = F := by
      funext A mA; apply propext
      refine ⟨fun hA ↦ ⟨h_fin_bar A hA, ?_, fun a b c ↦ ?_⟩, h_ext A⟩
      · rw [← hF_dist, ← h_dist]; exact fun r hr ↦ mem_classDistSet.mpr ⟨A, mA, hA, hr⟩
      · have ha : dist a b ∈ R := hF_dist ▸ h_dist ▸ dist_mem_class hA a b
        have hb : dist a c ∈ R := hF_dist ▸ h_dist ▸ dist_mem_class hA a c
        exact ⟨ha, hb, triangle_unique_of_hereditary_AP h_iso h_hered h_ap
          (scheme_isTriangle hR ht1 ht2 ⟨dist a b, ha⟩ ⟨dist a c, hb⟩) (isTriangle_dist a b c)
          (h_ext _ (triangleSpace_schemeClass hR ht1 ht2 ⟨dist a b, ha⟩ ⟨dist a c, hb⟩))
          (h_hered hA ⟨(TriangleSpace.embedOfDist (isTriangle_dist a b c) rfl rfl rfl).comp
            (uliftDownEmb _)⟩)⟩
    change HasAP F; rwa [← h_eq]

end SchemeClassSection

/-! ### Affine-lines counterexample in $\mathbb{Z}_3 \times \mathbb{Z}_3$ -/

section AffineLineExample

/-- Maps `none` to `0` and each `(x, y) : ZMod 3 × ZMod 3` into `[1, 2]`. -/
noncomputable def affineLineDistVal : Option (ZMod 3 × ZMod 3) → ℝ
  | none => 0
  | some (x, y) => 1 + ((x.val * 3 + y.val : ℕ) : ℝ) / 9

@[simp, grind =] theorem affineLineDistVal_none : affineLineDistVal none = 0 := rfl
@[simp, grind =] theorem affineLineDistVal_some (x y : ZMod 3) :
    affineLineDistVal (some (x, y)) = 1 + ((x.val * 3 + y.val : ℕ) : ℝ) / 9 := rfl

/-- The map `affineLineDistVal` is injective. -/
theorem affineLineDistVal_injective : Function.Injective affineLineDistVal := by
  rintro (_ | ⟨x₁, y₁⟩) (_ | ⟨x₂, y₂⟩) h
  · rfl
  · simp only [affineLineDistVal_none, affineLineDistVal_some] at h
    have : (0 : ℝ) ≤ ((x₂.val * 3 + y₂.val : ℕ) : ℝ) / 9 := by positivity
    linarith
  · simp only [affineLineDistVal_none, affineLineDistVal_some] at h
    have : (0 : ℝ) ≤ ((x₁.val * 3 + y₁.val : ℕ) : ℝ) / 9 := by positivity
    linarith
  · simp only [affineLineDistVal_some] at h
    have hdiv := add_left_cancel h
    rw [div_left_inj₀ (by norm_num : (9 : ℝ) ≠ 0)] at hdiv
    have hnat : x₁.val * 3 + y₁.val = x₂.val * 3 + y₂.val := by exact_mod_cast hdiv
    have hx₁ := ZMod.val_lt x₁; have hy₁ := ZMod.val_lt y₁
    have hx₂ := ZMod.val_lt x₂; have hy₂ := ZMod.val_lt y₂
    have hx : x₁ = x₂ := ZMod.val_injective 3 (by omega)
    have hy : y₁ = y₂ := ZMod.val_injective 3 (by omega)
    exact congrArg some (Prod.ext hx hy)

/-- The $10$-element distance set in $\{0\} \cup [1, 2]$ indexed by `Option (ZMod 3 × ZMod 3)`. -/
noncomputable def affineLineDistSet : Set ℝ := Set.range affineLineDistVal

/-- Definitional expansion of `affineLineDistSet`. -/
theorem affineLineDistSet_def : affineLineDistSet = Set.range affineLineDistVal := rfl

/-- Zero belongs to `affineLineDistSet`. -/
theorem zero_mem_affineLineDistSet : (0 : ℝ) ∈ affineLineDistSet := ⟨none, rfl⟩

/-- Every element of `affineLineDistSet` lies in `{0} ∪ [1, 2]`. -/
theorem affineLineDistSet_subset : affineLineDistSet ⊆ insert 0 (Set.Icc (1 : ℝ) 2) := by
  rintro r ⟨_ | ⟨x, y⟩, rfl⟩
  · exact Set.mem_insert 0 _
  · right; rw [affineLineDistVal_some]
    have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    have hle : ((x.val * 3 + y.val : ℕ) : ℝ) ≤ 8 := by
      exact_mod_cast (by omega : x.val * 3 + y.val ≤ 8)
    have : (0 : ℝ) ≤ ((x.val * 3 + y.val : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Every element of `affineLineDistSet` is nonnegative. -/
theorem nonneg_of_mem_affineLineDistSet (r : ℝ) (hr : r ∈ affineLineDistSet) : 0 ≤ r :=
  (affineLineDistSet_subset hr).elim (fun h ↦ h ▸ le_rfl) fun h ↦ le_trans zero_le_one h.1

/-- Canonical bijection `Option (ZMod 3 × ZMod 3) ≃ affineLineDistSet`. -/
noncomputable def affineLineEquiv : Option (ZMod 3 × ZMod 3) ≃ affineLineDistSet :=
  Equiv.ofBijective (fun x ↦ ⟨affineLineDistVal x, x, rfl⟩)
    ⟨fun _ _ h ↦ affineLineDistVal_injective (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Binary affine-line operation on `Option (ZMod 3 × ZMod 3)`. -/
def affineLineOp :
    Option (ZMod 3 × ZMod 3) → Option (ZMod 3 × ZMod 3) → Option (ZMod 3 × ZMod 3)
  | none, q => q | p, none => p
  | some v, some w => if v = w then none else some (-(v + w))

/-- The symmetric involutive distance scheme on `affineLineDistSet`. -/
noncomputable def affineLineScheme :
    affineLineDistSet → affineLineDistSet → affineLineDistSet :=
  fun p q ↦ affineLineEquiv (affineLineOp (affineLineEquiv.symm p) (affineLineEquiv.symm q))

private lemma affineLineOp_comm (a b : Option (ZMod 3 × ZMod 3)) :
    affineLineOp a b = affineLineOp b a := by
  rcases a with _ | v <;> rcases b with _ | w <;> first | rfl | dsimp only [affineLineOp]
  by_cases h : v = w
  · subst h; simp
  · have h' : w ≠ v := fun hw ↦ h hw.symm; simp [h, h', add_comm]

private lemma affineLineOp_invol (a b : Option (ZMod 3 × ZMod 3)) :
    affineLineOp (affineLineOp a b) b = a := by
  have hz3 : ∀ x : ZMod 3, x + x + x = 0 := by decide
  rcases a with _ | v <;> rcases b with _ | w
  · rfl
  · simp [affineLineOp]
  · rfl
  · dsimp only [affineLineOp]; by_cases h : v = w
    · subst h; simp
    · have hw3 : w + w + w = 0 := Prod.ext (hz3 w.1) (hz3 w.2)
      have hne : -(v + w) ≠ w := fun heq ↦ by
        have hsum : (v + w) + w = 0 := by nth_rw 2 [← heq]; exact add_neg_cancel _
        have hvw : v + (w + w + w) = w := by
          calc v + (w + w + w) = (v + w) + w + w := by abel
            _ = 0 + w := by rw [hsum]
            _ = w := zero_add w
        rw [hw3, add_zero] at hvw; exact h hvw
      have hback : -(-(v + w) + w) = v := by abel
      simp only [h, ↓reduceIte, hne, hback]

private lemma affineLineEquiv_symm_coe (p : affineLineDistSet) :
    affineLineDistVal (affineLineEquiv.symm p) = p :=
  congrArg Subtype.val (Equiv.apply_symm_apply affineLineEquiv p)

/-- `affineLineDistSet` has cardinality `10`. -/
theorem affineLineDistSet_ncard : affineLineDistSet.ncard = 10 := by
  rw [affineLineDistSet_def, Set.ncard_range_of_injective affineLineDistVal_injective]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- `affineLineScheme` is symmetric and subadditive:
`affineLineScheme p q = affineLineScheme q p` and `(affineLineScheme p q : ℝ) ≤ p + q`. -/
theorem affineLineScheme_symm_le (p q : affineLineDistSet) :
    affineLineScheme p q = affineLineScheme q p ∧ (affineLineScheme p q : ℝ) ≤ p + q := by
  refine ⟨congrArg affineLineEquiv (affineLineOp_comm _ _), ?_⟩
  change affineLineDistVal (affineLineOp (affineLineEquiv.symm p) (affineLineEquiv.symm q)) ≤ p + q
  rw [← affineLineEquiv_symm_coe p, ← affineLineEquiv_symm_coe q]
  have hge : ∀ v : ZMod 3 × ZMod 3, (1 : ℝ) ≤ affineLineDistVal (some v) := fun ⟨x, y⟩ ↦ by
    rw [affineLineDistVal_some]
    have : (0 : ℝ) ≤ ((x.val * 3 + y.val : ℕ) : ℝ) / 9 := by positivity
    linarith
  rcases affineLineEquiv.symm p with _ | v <;> rcases affineLineEquiv.symm q with _ | w
  · simp [affineLineOp]
  · simp [affineLineOp]
  · simp [affineLineOp]
  · have h1 := hge v; have h2 := hge w
    have hle : affineLineDistVal (affineLineOp (some v) (some w)) ≤ 2 :=
      (affineLineDistSet_subset ⟨_, rfl⟩).elim (fun h ↦ h ▸ by norm_num) (·.2)
    linarith

/-- `affineLineScheme` is involutive and fixes `0` on the right:
`affineLineScheme (affineLineScheme p q) q = p` and `affineLineScheme p 0 = p`. -/
theorem affineLineScheme_invol_zero (p q : affineLineDistSet) :
    affineLineScheme (affineLineScheme p q) q = p ∧
      affineLineScheme p ⟨0, zero_mem_affineLineDistSet⟩ = p := by
  have hzero : affineLineEquiv.symm ⟨0, zero_mem_affineLineDistSet⟩ = none :=
    (Equiv.symm_apply_eq affineLineEquiv).mpr (Subtype.ext rfl)
  refine ⟨?_, ?_⟩
  · dsimp only [affineLineScheme]
    rw [Equiv.symm_apply_apply, affineLineOp_invol, Equiv.apply_symm_apply]
  · dsimp only [affineLineScheme]; rw [hzero]
    cases h : affineLineEquiv.symm p <;> simp [affineLineOp, ← h, Equiv.apply_symm_apply]

/-- `affineLineScheme` fails coherence on `(0, 1), (0, 2), (1, 0), (2, 0)`. -/
theorem not_affineLineScheme_coherence :
    ¬ ∀ p q p' q' : affineLineDistSet,
      affineLineScheme p q = affineLineScheme p' q' →
        affineLineScheme p p' = affineLineScheme q q' := by
  intro hcoh
  let p := affineLineEquiv (some (0, 1)); let q := affineLineEquiv (some (0, 2))
  let p' := affineLineEquiv (some (1, 0)); let q' := affineLineEquiv (some (2, 0))
  have ev : ∀ a b : ZMod 3 × ZMod 3, a ≠ b →
      affineLineScheme (affineLineEquiv (some a)) (affineLineEquiv (some b)) =
        affineLineEquiv (some (-(a + b))) := fun a b hab ↦ by
    dsimp only [affineLineScheme]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [affineLineOp, hab]
  have hpq : affineLineScheme p q = affineLineEquiv (some (0, 0)) := by
    rw [ev _ _ (by decide), show -(((0 : ZMod 3), (1 : ZMod 3)) + (0, 2)) = (0, 0) by decide]
  have hpq' : affineLineScheme p' q' = affineLineEquiv (some (0, 0)) := by
    rw [ev _ _ (by decide), show -(((1 : ZMod 3), (0 : ZMod 3)) + (2, 0)) = (0, 0) by decide]
  have hpp' : affineLineScheme p p' = affineLineEquiv (some (2, 2)) := by
    rw [ev _ _ (by decide), show -(((0 : ZMod 3), (1 : ZMod 3)) + (1, 0)) = (2, 2) by decide]
  have hqq' : affineLineScheme q q' = affineLineEquiv (some (1, 1)) := by
    rw [ev _ _ (by decide), show -(((0 : ZMod 3), (2 : ZMod 3)) + (2, 0)) = (1, 1) by decide]
  have heq := hcoh p q p' q' (hpq.trans hpq'.symm)
  rw [hpp', hqq'] at heq; exact absurd (affineLineEquiv.injective heq) (by decide)

/-- The class `SchemeClass affineLineDistSet affineLineScheme` fails AP. -/
theorem not_hasAP_schemeClass_affineLine :
    ¬ HasAP.{u} (SchemeClass affineLineDistSet affineLineScheme) := by
  rw [SchemeClass.hasAP_iff nonneg_of_mem_affineLineDistSet
    affineLineScheme_symm_le affineLineScheme_invol_zero]
  exact not_affineLineScheme_coherence

end AffineLineExample

end Papers.arxiv_2305_03163
