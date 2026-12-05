module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Analysis.Convex.Function
import Mathlib.Data.EReal.Basic

/-!
# Moreau Upper Addition, Characteristic Indicators, and Convex Bifunctions

Local support module providing Moreau upper addition `EReal.upperAdd`, extended-real characteristic
indicators `VariationalAnalysis.charIndicator`, and Rockafellar convex bifunctions
`Optimization.ConvexBifunction` with inf-multiplication composition, direct sums, linear/affine
graph indicators, convex-relation indicators, parameterized convex programs, and diagonal
duplication/merge morphisms.
-/

public section

namespace EReal

/-- Moreau upper addition on `EReal`: `⊤` is absorbing (`⊤ +̇ ⊥ = ⊥ +̇ ⊤ = ⊤`), agreeing with
standard `EReal` addition whenever neither operand is `⊤`. -/
noncomputable def upperAdd (a b : EReal) : EReal := by
  classical exact if a = ⊤ ∨ b = ⊤ then ⊤ else a + b

@[simp]
theorem top_upperAdd (b : EReal) : upperAdd ⊤ b = ⊤ := by
  classical simp [upperAdd]

@[simp]
theorem upperAdd_top (a : EReal) : upperAdd a ⊤ = ⊤ := by
  classical simp [upperAdd]

@[simp]
theorem zero_upperAdd (b : EReal) : upperAdd 0 b = b := by
  classical
  unfold upperAdd
  by_cases hb : b = ⊤ <;> simp [hb]

@[simp]
theorem upperAdd_zero (a : EReal) : upperAdd a 0 = a := by
  classical
  unfold upperAdd
  by_cases ha : a = ⊤ <;> simp [ha]

@[simp]
theorem coe_upperAdd_coe (r s : ℝ) :
    upperAdd (r : EReal) (s : EReal) = ((r + s : ℝ) : EReal) := by
  classical simp [upperAdd, EReal.coe_add]

theorem upperAdd_comm (a b : EReal) : upperAdd a b = upperAdd b a := by
  classical
  unfold upperAdd
  by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤ <;> simp [ha, hb, add_comm]

theorem upperAdd_eq_add_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    upperAdd a b = a + b := by
  classical
  unfold upperAdd
  by_cases hat : a = ⊤
  · subst hat; simp [EReal.top_add_of_ne_bot hb]
  · by_cases hbt : b = ⊤
    · subst hbt; simp [EReal.add_top_of_ne_bot ha]
    · simp [hat, hbt]

theorem upperAdd_assoc (a b c : EReal) :
    upperAdd (upperAdd a b) c = upperAdd a (upperAdd b c) := by
  classical
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    induction c using EReal.rec <;>
    simp [upperAdd, ← EReal.coe_add, add_assoc]

theorem upperAdd_left_comm (a b c : EReal) :
    upperAdd a (upperAdd b c) = upperAdd b (upperAdd a c) := by
  rw [← upperAdd_assoc, upperAdd_comm a b, upperAdd_assoc]

theorem upperAdd_right_comm (a b c : EReal) :
    upperAdd (upperAdd a b) c = upperAdd (upperAdd a c) b := by
  rw [upperAdd_assoc, upperAdd_comm b c, ← upperAdd_assoc]

private lemma upperAdd_mono {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    upperAdd a₁ b₁ ≤ upperAdd a₂ b₂ := by
  classical
  induction a₁ using EReal.rec <;> induction a₂ using EReal.rec <;>
    induction b₁ using EReal.rec <;> induction b₂ using EReal.rec <;>
    simp only [upperAdd, EReal.coe_le_coe_iff, ← EReal.coe_add] at ha hb ⊢ <;>
    simp_all [add_le_add]

private lemma upperAdd_bot_of_ne_top {a : EReal} (ha : a ≠ ⊤) : upperAdd a ⊥ = ⊥ := by
  classical simp [upperAdd, ha]

private lemma bot_upperAdd_of_ne_top {b : EReal} (hb : b ≠ ⊤) : upperAdd ⊥ b = ⊥ := by
  rw [upperAdd_comm]; exact upperAdd_bot_of_ne_top hb

private lemma le_coe_of_forall_pos_le_add {x : EReal} {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((t + ε : ℝ) : EReal)) : x ≤ (t : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    have := h 1 zero_lt_one
    exact (EReal.coe_ne_top _ (top_le_iff.mp this)).elim
  | coe z =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

theorem upperAdd_iInf {ι : Sort*} (a : EReal) (f : ι → EReal) :
    upperAdd a (⨅ i, f i) = ⨅ i, upperAdd a (f i) := by
  induction a using EReal.rec with
  | bot =>
    by_cases hall : ∀ i, f i = ⊤
    · have h1 : (⨅ i, f i) = ⊤ := iInf_eq_top.mpr hall
      rw [h1, upperAdd_top]
      symm
      exact iInf_eq_top.mpr fun i ↦ by rw [hall i, upperAdd_top]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have h1 : (⨅ i, f i) ≠ ⊤ := fun ht ↦ hi₀ (iInf_eq_top.mp ht i₀)
      rw [bot_upperAdd_of_ne_top h1]
      symm
      exact le_antisymm (iInf_le_of_le i₀ (by rw [bot_upperAdd_of_ne_top hi₀])) bot_le
  | top =>
    rw [top_upperAdd]
    symm
    exact iInf_eq_top.mpr fun _ ↦ top_upperAdd _
  | coe r =>
    have hcoe : ∀ b : EReal, upperAdd (r : EReal) b = (r : EReal) + b := fun b ↦ by
      classical
      unfold upperAdd
      by_cases hb : b = ⊤
      · subst hb; simp [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]
      · simp [hb]
    simp_rw [hcoe]
    refine le_antisymm (le_iInf fun i ↦ add_le_add_right (iInf_le f i) _) ?_
    have hstep : ∀ c : ℝ, (⨅ i, f i) < (c : EReal) →
        (⨅ i, ((r : EReal) + f i)) ≤ ((r + c : ℝ) : EReal) := fun c hc ↦ by
      obtain ⟨i, hi⟩ := iInf_lt_iff.mp hc
      exact (iInf_le _ i).trans (by rw [EReal.coe_add]; exact add_le_add_right hi.le _)
    induction hinf : (⨅ i, f i) using EReal.rec with
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]
      exact le_top
    | bot =>
      rw [show (r : EReal) + ⊥ = ⊥ by simp]
      induction hval : (⨅ i, ((r : EReal) + f i)) using EReal.rec with
      | bot => exact le_rfl
      | top =>
        have hle := hstep 0 (by rw [hinf]; exact EReal.bot_lt_coe 0)
        rw [hval] at hle
        exact (EReal.coe_ne_top _ (top_le_iff.mp hle)).elim
      | coe z =>
        have hle := hstep (z - r - 1) (by rw [hinf]; exact EReal.bot_lt_coe _)
        rw [hval, EReal.coe_le_coe_iff] at hle
        linarith
    | coe x =>
      rw [← EReal.coe_add]
      refine le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
      have hle := hstep (x + ε) (by rw [hinf, EReal.coe_lt_coe_iff]; linarith)
      rwa [show r + (x + ε) = r + x + ε by ring] at hle

theorem iInf_upperAdd {ι : Sort*} (f : ι → EReal) (b : EReal) :
    upperAdd (⨅ i, f i) b = ⨅ i, upperAdd (f i) b := by
  rw [upperAdd_comm, upperAdd_iInf]
  exact iInf_congr fun i ↦ upperAdd_comm b (f i)

private lemma ne_top_of_convex_epigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {x₁ x₂ : E} (h₁ : f x₁ ≠ ⊤) (h₂ : f x₂ ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x₁ + b • x₂) ≠ ⊤ := by
  have hm₁ : ∃ r₁ : ℝ, f x₁ ≤ (r₁ : EReal) := by
    induction hfx : f x₁ using EReal.rec with
    | bot => exact ⟨0, bot_le⟩
    | top => exact (h₁ hfx).elim
    | coe r => exact ⟨r, le_rfl⟩
  have hm₂ : ∃ r₂ : ℝ, f x₂ ≤ (r₂ : EReal) := by
    induction hfx : f x₂ using EReal.rec with
    | bot => exact ⟨0, bot_le⟩
    | top => exact (h₂ hfx).elim
    | coe r => exact ⟨r, le_rfl⟩
  obtain ⟨r₁, hr₁⟩ := hm₁
  obtain ⟨r₂, hr₂⟩ := hm₂
  have hc := hf (x := (x₁, r₁)) hr₁ (y := (x₂, r₂)) hr₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  intro htop
  rw [htop] at hc
  exact EReal.coe_ne_top _ (top_le_iff.mp hc)

private lemma eq_bot_of_convex_epigraph_left {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {x₁ x₂ : E} (h₁ : f x₁ = ⊥) (h₂ : f x₂ ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x₁ + b • x₂) = ⊥ := by
  have hm₂ : ∃ r₂ : ℝ, f x₂ ≤ (r₂ : EReal) := by
    induction hfx : f x₂ using EReal.rec with
    | bot => exact ⟨0, bot_le⟩
    | top => exact (h₂ hfx).elim
    | coe r => exact ⟨r, le_rfl⟩
  obtain ⟨r₂, hr₂⟩ := hm₂
  have hall : ∀ y : ℝ, f (a • x₁ + b • x₂) ≤ (y : EReal) := fun y ↦ by
    let r₁ : ℝ := (y - b * r₂) / a
    have hr₁ : f x₁ ≤ (r₁ : EReal) := by rw [h₁]; exact bot_le
    have hc := hf (x := (x₁, r₁)) hr₁ (y := (x₂, r₂)) hr₂ ha.le hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
    have heq : a * r₁ + b * r₂ = y := by
      dsimp only [r₁]
      rw [mul_div_cancel₀ _ ha.ne']
      ring
    rwa [heq] at hc
  induction hfx : f (a • x₁ + b • x₂) using EReal.rec with
  | bot => rfl
  | top =>
    have := hall 0
    rw [hfx] at this
    exact (EReal.coe_ne_top 0 (top_le_iff.mp this)).elim
  | coe z =>
    have := hall (z - 1)
    rw [hfx, EReal.coe_le_coe_iff] at this
    linarith

theorem convex_epigraph_upperAdd {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | upperAdd (f p.1) (g p.1) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using h₁
  have hf1 : f x₁ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top _ (top_le_iff.mp (by rwa [ht, top_upperAdd] at h₁))
  have hg1 : g x₁ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top _ (top_le_iff.mp (by rwa [ht, upperAdd_top] at h₁))
  have hf2 : f x₂ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top _ (top_le_iff.mp (by rwa [ht, top_upperAdd] at h₂))
  have hg2 : g x₂ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top _ (top_le_iff.mp (by rwa [ht, upperAdd_top] at h₂))
  have hf_nt : f (a • x₁ + b • x₂) ≠ ⊤ := ne_top_of_convex_epigraph hf hf1 hf2 ha hb hab
  have hg_nt : g (a • x₁ + b • x₂) ≠ ⊤ := ne_top_of_convex_epigraph hg hg1 hg2 ha hb hab
  by_cases hfb1 : f x₁ = ⊥
  · rw [eq_bot_of_convex_epigraph_left hf hfb1 hf2 ha_pos hb hab, bot_upperAdd_of_ne_top hg_nt]
    exact bot_le
  by_cases hfb2 : f x₂ = ⊥
  · have hbot : f (a • x₁ + b • x₂) = ⊥ := by
      rw [add_comm]
      exact eq_bot_of_convex_epigraph_left hf hfb2 hf1 hb_pos ha (add_comm a b ▸ hab)
    rw [hbot, bot_upperAdd_of_ne_top hg_nt]; exact bot_le
  by_cases hgb1 : g x₁ = ⊥
  · rw [eq_bot_of_convex_epigraph_left hg hgb1 hg2 ha_pos hb hab, upperAdd_bot_of_ne_top hf_nt]
    exact bot_le
  by_cases hgb2 : g x₂ = ⊥
  · have hbot : g (a • x₁ + b • x₂) = ⊥ := by
      rw [add_comm]
      exact eq_bot_of_convex_epigraph_left hg hgb2 hg1 hb_pos ha (add_comm a b ▸ hab)
    rw [hbot, upperAdd_bot_of_ne_top hf_nt]; exact bot_le
  have hr1 : f x₁ = ((f x₁).toReal : EReal) := (EReal.coe_toReal hf1 hfb1).symm
  have hr2 : f x₂ = ((f x₂).toReal : EReal) := (EReal.coe_toReal hf2 hfb2).symm
  have hs1 : g x₁ = ((g x₁).toReal : EReal) := (EReal.coe_toReal hg1 hgb1).symm
  have hs2 : g x₂ = ((g x₂).toReal : EReal) := (EReal.coe_toReal hg2 hgb2).symm
  have hle1 : (f x₁).toReal + (g x₁).toReal ≤ t₁ := by
    rw [hr1, hs1, coe_upperAdd_coe, EReal.coe_le_coe_iff] at h₁; exact h₁
  have hle2 : (f x₂).toReal + (g x₂).toReal ≤ t₂ := by
    rw [hr2, hs2, coe_upperAdd_coe, EReal.coe_le_coe_iff] at h₂; exact h₂
  have hcf := hf (x := (x₁, (f x₁).toReal)) hr1.le (y := (x₂, (f x₂).toReal)) hr2.le ha hb hab
  have hcg := hg (x := (x₁, (g x₁).toReal)) hs1.le (y := (x₂, (g x₂).toReal)) hs2.le ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcf hcg
  calc upperAdd (f (a • x₁ + b • x₂)) (g (a • x₁ + b • x₂))
      ≤ upperAdd ((a * (f x₁).toReal + b * (f x₂).toReal : ℝ) : EReal)
          ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) := upperAdd_mono hcf hcg
    _ = ((a * ((f x₁).toReal + (g x₁).toReal) +
          b * ((f x₂).toReal + (g x₂).toReal) : ℝ) : EReal) := by
        rw [coe_upperAdd_coe]; congr 1; ring
    _ ≤ ((a * t₁ + b * t₂ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        exact add_le_add (mul_le_mul_of_nonneg_left hle1 ha) (mul_le_mul_of_nonneg_left hle2 hb)

theorem convex_epigraph_iInf_snd {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {H : E × F → EReal}
    (hH : Convex ℝ {q : (E × F) × ℝ | H q.1 ≤ (q.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | (⨅ y : F, H (p.1, y)) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  refine le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₁ : (⨅ y : F, H (x₁, y)) < ((t₁ + ε : ℝ) : EReal) :=
    h₁.trans_lt (by rw [EReal.coe_lt_coe_iff]; linarith)
  have hlt₂ : (⨅ y : F, H (x₂, y)) < ((t₂ + ε : ℝ) : EReal) :=
    h₂.trans_lt (by rw [EReal.coe_lt_coe_iff]; linarith)
  obtain ⟨y₁, hy₁⟩ := iInf_lt_iff.mp hlt₁
  obtain ⟨y₂, hy₂⟩ := iInf_lt_iff.mp hlt₂
  have hc := hH (x := ((x₁, y₁), t₁ + ε)) hy₁.le (y := ((x₂, y₂), t₂ + ε)) hy₂.le ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  refine (iInf_le _ (a • y₁ + b • y₂)).trans (hc.trans_eq ?_)
  congr 1
  nlinarith

end EReal

namespace VariationalAnalysis

/-- Extended-real characteristic indicator `δ_S(x)`: `0` on `S` and `⊤` off `S`. -/
noncomputable def charIndicator {α : Type*} (S : Set α) (x : α) : EReal := by
  classical exact if x ∈ S then 0 else ⊤

@[simp]
theorem charIndicator_of_mem {α : Type*} {S : Set α} {x : α} (hx : x ∈ S) :
    charIndicator S x = 0 := by
  classical simp [charIndicator, hx]

@[simp]
theorem charIndicator_of_notMem {α : Type*} {S : Set α} {x : α} (hx : x ∉ S) :
    charIndicator S x = ⊤ := by
  classical simp [charIndicator, hx]

@[simp]
theorem charIndicator_ne_bot {α : Type*} (S : Set α) (x : α) :
    charIndicator S x ≠ ⊥ := by
  classical
  unfold charIndicator
  split_ifs <;> simp

end VariationalAnalysis

namespace Optimization

/-- A Rockafellar convex bifunction `U ⇸ X` is a jointly convex extended-real function
`U × X → EReal`, witnessed by convexity of its real epigraph. -/
structure ConvexBifunction (U X : Type*) [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X] : Type _ where
  /-- Underlying extended-real function on `U × X`. -/
  toFun : U × X → EReal
  /-- Joint convexity witnessed by convexity of the real epigraph. -/
  convex_epigraph : Convex ℝ {p : (U × X) × ℝ | toFun p.1 ≤ (p.2 : EReal)}

namespace ConvexBifunction

section Basic

variable {U X Y Z : Type*}
  [AddCommMonoid U] [Module ℝ U]
  [AddCommMonoid X] [Module ℝ X]
  [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]

instance : FunLike (ConvexBifunction U X) (U × X) EReal where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; congr

@[simp]
theorem toFun_eq_coe (F : ConvexBifunction U X) : F.toFun = ⇑F := by
  rfl

@[ext]
theorem ext' {F G : ConvexBifunction U X} (h : ∀ p : U × X, F p = G p) : F = G :=
  DFunLike.ext F G h

/-- Characteristic indicator convex bifunction of a convex relation `R ⊆ U × X`. -/
noncomputable def ofConvexRel {R : Set (U × X)} (hR : Convex ℝ R) : ConvexBifunction U X where
  toFun p := VariationalAnalysis.charIndicator R p
  convex_epigraph := by
    rintro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hp₁ : p₁ ∈ R := by
      by_contra hnm
      rw [VariationalAnalysis.charIndicator_of_notMem hnm] at h₁
      exact EReal.coe_ne_top _ (top_le_iff.mp h₁)
    have hp₂ : p₂ ∈ R := by
      by_contra hnm
      rw [VariationalAnalysis.charIndicator_of_notMem hnm] at h₂
      exact EReal.coe_ne_top _ (top_le_iff.mp h₂)
    rw [VariationalAnalysis.charIndicator_of_mem hp₁, EReal.coe_nonneg] at h₁
    rw [VariationalAnalysis.charIndicator_of_mem hp₂, EReal.coe_nonneg] at h₂
    rw [VariationalAnalysis.charIndicator_of_mem (hR hp₁ hp₂ ha hb hab), EReal.coe_nonneg]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)

theorem ofConvexRel_def {R : Set (U × X)} (hR : Convex ℝ R) :
    ⇑(ofConvexRel hR) = VariationalAnalysis.charIndicator R := by
  rfl

@[simp]
theorem ofConvexRel_apply {R : Set (U × X)} (hR : Convex ℝ R) (p : U × X) :
    ofConvexRel hR p = VariationalAnalysis.charIndicator R p := by
  rfl

/-- Identity convex bifunction `δ_{x = y}` on `X`. -/
noncomputable def id (X : Type*) [AddCommMonoid X] [Module ℝ X] : ConvexBifunction X X :=
  ofConvexRel (R := {p : X × X | p.1 = p.2}) (by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b _ _ _
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at h₁ h₂ ⊢
    rw [h₁, h₂])

theorem id_apply (p : X × X) :
    id X p = by classical exact if p.1 = p.2 then (0 : EReal) else ⊤ := by
  rfl

@[simp]
theorem id_apply_self (x : X) : id X (x, x) = 0 := by
  change VariationalAnalysis.charIndicator {p : X × X | p.1 = p.2} (x, x) = 0
  exact VariationalAnalysis.charIndicator_of_mem rfl

theorem id_apply_of_ne {x y : X} (h : x ≠ y) : id X (x, y) = ⊤ := by
  change VariationalAnalysis.charIndicator {p : X × X | p.1 = p.2} (x, y) = ⊤
  exact VariationalAnalysis.charIndicator_of_notMem h

/-- Inf-multiplication composition `(G.comp F) (u, z) = ⨅ y, F(u, y) +̇ G(y, z)`. -/
noncomputable def comp (G : ConvexBifunction X Y) (F : ConvexBifunction U X) :
    ConvexBifunction U Y where
  toFun uz := ⨅ x : X, EReal.upperAdd (F (uz.1, x)) (G (x, uz.2))
  convex_epigraph := by
    rintro ⟨⟨u₁, y₁⟩, t₁⟩ h₁ ⟨⟨u₂, y₂⟩, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    refine EReal.le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt1 : (⨅ x : X, EReal.upperAdd (F (u₁, x)) (G (x, y₁))) < ((t₁ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt h₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hlt2 : (⨅ x : X, EReal.upperAdd (F (u₂, x)) (G (x, y₂))) < ((t₂ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt h₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.mp hlt1
    obtain ⟨x₂, hx₂⟩ := iInf_lt_iff.mp hlt2
    have hF_epi : Convex ℝ {p : ((U × X) × Y) × ℝ | F (p.1.1.1, p.1.1.2) ≤ (p.2 : EReal)} := by
      rintro ⟨⟨⟨u₁', x₁'⟩, y₁'⟩, s₁⟩ hs₁ ⟨⟨⟨u₂', x₂'⟩, y₂'⟩, s₂⟩ hs₂ c d hc hd hcd
      exact F.convex_epigraph (x := ((u₁', x₁'), s₁)) hs₁ (y := ((u₂', x₂'), s₂)) hs₂ hc hd hcd
    have hG_epi : Convex ℝ {p : ((U × X) × Y) × ℝ | G (p.1.1.2, p.1.2) ≤ (p.2 : EReal)} := by
      rintro ⟨⟨⟨u₁', x₁'⟩, y₁'⟩, s₁⟩ hs₁ ⟨⟨⟨u₂', x₂'⟩, y₂'⟩, s₂⟩ hs₂ c d hc hd hcd
      exact G.convex_epigraph (x := ((x₁', y₁'), s₁)) hs₁ (y := ((x₂', y₂'), s₂)) hs₂ hc hd hcd
    have hFG := EReal.convex_epigraph_upperAdd
      (f := fun p : (U × X) × Y ↦ F (p.1.1, p.1.2))
      (g := fun p : (U × X) × Y ↦ G (p.1.2, p.2)) hF_epi hG_epi
    have hcomb := hFG (x := (((u₁, x₁), y₁), t₁ + ε)) hx₁.le
      (y := (((u₂, x₂), y₂), t₂ + ε)) hx₂.le ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hrhs : a * (t₁ + ε) + b * (t₂ + ε) = (a * t₁ + b * t₂) + ε := by
      linear_combination ε * hab
    rw [hrhs] at hcomb
    exact (iInf_le _ (a • x₁ + b • x₂)).trans hcomb

theorem comp_apply (G : ConvexBifunction X Y) (F : ConvexBifunction U X) (u : U) (y : Y) :
    G.comp F (u, y) = ⨅ x : X, EReal.upperAdd (F (u, x)) (G (x, y)) := by
  rfl

@[simp]
theorem id_comp (F : ConvexBifunction U X) : (id X).comp F = F := by
  ext ⟨u, x⟩
  rw [comp_apply]
  refine le_antisymm ((iInf_le _ x).trans (by rw [id_apply_self, EReal.upperAdd_zero])) ?_
  refine le_iInf fun y ↦ ?_
  by_cases h : y = x
  · subst h; rw [id_apply_self, EReal.upperAdd_zero]
  · rw [id_apply_of_ne h, EReal.upperAdd_top]; exact le_top

@[simp]
theorem comp_id (F : ConvexBifunction U X) : F.comp (id U) = F := by
  ext ⟨u, x⟩
  rw [comp_apply]
  refine le_antisymm ((iInf_le _ u).trans (by rw [id_apply_self, EReal.zero_upperAdd])) ?_
  refine le_iInf fun v ↦ ?_
  by_cases h : u = v
  · subst h; rw [id_apply_self, EReal.zero_upperAdd]
  · rw [id_apply_of_ne h, EReal.top_upperAdd]; exact le_top

theorem comp_assoc (H : ConvexBifunction Y Z) (G : ConvexBifunction X Y)
    (F : ConvexBifunction U X) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  ext ⟨u, z⟩
  simp only [comp_apply, EReal.upperAdd_iInf, EReal.iInf_upperAdd, EReal.upperAdd_assoc]
  exact iInf_comm

/-- Transport a convex bifunction along domain and codomain linear equivalences. -/
noncomputable def congr {U' X' : Type*} [AddCommMonoid U'] [Module ℝ U']
    [AddCommMonoid X'] [Module ℝ X']
    (F : ConvexBifunction U X) (eU : U ≃ₗ[ℝ] U') (eX : X ≃ₗ[ℝ] X') :
    ConvexBifunction U' X' where
  toFun p := F (eU.symm p.1, eX.symm p.2)
  convex_epigraph := by
    rintro ⟨⟨u₁, x₁⟩, t₁⟩ h₁ ⟨⟨u₂, x₂⟩, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul]
      at h₁ h₂ ⊢
    exact F.convex_epigraph (x := ((eU.symm u₁, eX.symm x₁), t₁)) h₁
      (y := ((eU.symm u₂, eX.symm x₂), t₂)) h₂ ha hb hab

@[simp]
theorem congr_apply {U' X' : Type*} [AddCommMonoid U'] [Module ℝ U']
    [AddCommMonoid X'] [Module ℝ X']
    (eU : U ≃ₗ[ℝ] U') (eX : X ≃ₗ[ℝ] X') (F : ConvexBifunction U X) (u' : U') (x' : X') :
    F.congr eU eX (u', x') = F (eU.symm u', eX.symm x') := by
  rfl

@[simp]
theorem congr_refl (F : ConvexBifunction U X) :
    F.congr (LinearEquiv.refl ℝ U) (LinearEquiv.refl ℝ X) = F := by
  ext ⟨u, x⟩; rfl

theorem congr_trans {U' X' U'' X'' : Type*}
    [AddCommMonoid U'] [Module ℝ U'] [AddCommMonoid X'] [Module ℝ X']
    [AddCommMonoid U''] [Module ℝ U''] [AddCommMonoid X''] [Module ℝ X'']
    (F : ConvexBifunction U X)
    (eU₁ : U ≃ₗ[ℝ] U') (eX₁ : X ≃ₗ[ℝ] X')
    (eU₂ : U' ≃ₗ[ℝ] U'') (eX₂ : X' ≃ₗ[ℝ] X'') :
    (F.congr eU₁ eX₁).congr eU₂ eX₂ = F.congr (eU₁.trans eU₂) (eX₁.trans eX₂) := by
  ext ⟨u, x⟩; rfl

@[simp]
theorem congr_id {X' : Type*} [AddCommMonoid X'] [Module ℝ X'] (e : X ≃ₗ[ℝ] X') :
    (id X).congr e e = id X' := by
  ext ⟨x₁, x₂⟩
  simp only [congr_apply, id_apply]
  by_cases h : x₁ = x₂
  · subst h; simp
  · have h' : e.symm x₁ ≠ e.symm x₂ := fun heq ↦ h (e.symm.injective heq)
    simp [h, h']

theorem congr_comp {U' X' Y' : Type*}
    [AddCommMonoid U'] [Module ℝ U'] [AddCommMonoid X'] [Module ℝ X']
    [AddCommMonoid Y'] [Module ℝ Y']
    (G : ConvexBifunction X Y) (F : ConvexBifunction U X)
    (eU : U ≃ₗ[ℝ] U') (eX : X ≃ₗ[ℝ] X') (eY : Y ≃ₗ[ℝ] Y') :
    (G.congr eX eY).comp (F.congr eU eX) = (G.comp F).congr eU eY := by
  ext ⟨u', y'⟩
  simp only [comp_apply, congr_apply]
  exact eX.symm.toEquiv.iInf_congr (fun _ ↦ rfl)

/-- Product-sum (parallel tensor) of two convex bifunctions. -/
noncomputable def prodSum {U₁ X₁ U₂ X₂ : Type*}
    [AddCommMonoid U₁] [Module ℝ U₁] [AddCommMonoid X₁] [Module ℝ X₁]
    [AddCommMonoid U₂] [Module ℝ U₂] [AddCommMonoid X₂] [Module ℝ X₂]
    (F : ConvexBifunction U₁ X₁) (G : ConvexBifunction U₂ X₂) :
    ConvexBifunction (U₁ × U₂) (X₁ × X₂) where
  toFun p := EReal.upperAdd (F (p.1.1, p.2.1)) (G (p.1.2, p.2.2))
  convex_epigraph := by
    have hF : Convex ℝ {p : ((U₁ × U₂) × (X₁ × X₂)) × ℝ |
        F (p.1.1.1, p.1.2.1) ≤ (p.2 : EReal)} := by
      rintro ⟨⟨⟨u₁, u₂⟩, ⟨x₁, x₂⟩⟩, t₁⟩ h₁ ⟨⟨⟨v₁, v₂⟩, ⟨y₁, y₂⟩⟩, t₂⟩ h₂ a b ha hb hab
      exact F.convex_epigraph (x := ((u₁, x₁), t₁)) h₁ (y := ((v₁, y₁), t₂)) h₂ ha hb hab
    have hG : Convex ℝ {p : ((U₁ × U₂) × (X₁ × X₂)) × ℝ |
        G (p.1.1.2, p.1.2.2) ≤ (p.2 : EReal)} := by
      rintro ⟨⟨⟨u₁, u₂⟩, ⟨x₁, x₂⟩⟩, t₁⟩ h₁ ⟨⟨⟨v₁, v₂⟩, ⟨y₁, y₂⟩⟩, t₂⟩ h₂ a b ha hb hab
      exact G.convex_epigraph (x := ((u₂, x₂), t₁)) h₁ (y := ((v₂, y₂), t₂)) h₂ ha hb hab
    exact EReal.convex_epigraph_upperAdd
      (f := fun p : (U₁ × U₂) × (X₁ × X₂) ↦ F (p.1.1, p.2.1))
      (g := fun p : (U₁ × U₂) × (X₁ × X₂) ↦ G (p.1.2, p.2.2)) hF hG

@[simp]
theorem prodSum_apply {U₁ X₁ U₂ X₂ : Type*}
    [AddCommMonoid U₁] [Module ℝ U₁] [AddCommMonoid X₁] [Module ℝ X₁]
    [AddCommMonoid U₂] [Module ℝ U₂] [AddCommMonoid X₂] [Module ℝ X₂]
    (F : ConvexBifunction U₁ X₁) (G : ConvexBifunction U₂ X₂)
    (u₁ : U₁) (u₂ : U₂) (x₁ : X₁) (x₂ : X₂) :
    F.prodSum G ((u₁, u₂), (x₁, x₂)) = EReal.upperAdd (F (u₁, x₁)) (G (u₂, x₂)) := by
  rfl

@[simp]
theorem prodSum_id (X₁ X₂ : Type*) [AddCommMonoid X₁] [Module ℝ X₁]
    [AddCommMonoid X₂] [Module ℝ X₂] :
    (id X₁).prodSum (id X₂) = id (X₁ × X₂) := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  simp only [prodSum_apply, id_apply]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> simp [h₁, h₂]

theorem prodSum_comp {U₁ X₁ Y₁ U₂ X₂ Y₂ : Type*}
    [AddCommMonoid U₁] [Module ℝ U₁] [AddCommMonoid X₁] [Module ℝ X₁]
    [AddCommMonoid Y₁] [Module ℝ Y₁] [AddCommMonoid U₂] [Module ℝ U₂]
    [AddCommMonoid X₂] [Module ℝ X₂] [AddCommMonoid Y₂] [Module ℝ Y₂]
    (F₂ : ConvexBifunction X₁ Y₁) (F₁ : ConvexBifunction U₁ X₁)
    (G₂ : ConvexBifunction X₂ Y₂) (G₁ : ConvexBifunction U₂ X₂) :
    (F₂.prodSum G₂).comp (F₁.prodSum G₁) = (F₂.comp F₁).prodSum (G₂.comp G₁) := by
  ext ⟨⟨u₁, u₂⟩, ⟨y₁, y₂⟩⟩
  simp only [comp_apply, prodSum_apply, EReal.iInf_upperAdd, EReal.upperAdd_iInf]
  have hrearr : ∀ (x₁ : X₁) (x₂ : X₂),
      EReal.upperAdd (EReal.upperAdd (F₁ (u₁, x₁)) (G₁ (u₂, x₂)))
        (EReal.upperAdd (F₂ (x₁, y₁)) (G₂ (x₂, y₂))) =
      EReal.upperAdd (EReal.upperAdd (F₁ (u₁, x₁)) (F₂ (x₁, y₁)))
        (EReal.upperAdd (G₁ (u₂, x₂)) (G₂ (x₂, y₂))) := fun x₁ x₂ ↦ by
    rw [EReal.upperAdd_assoc, EReal.upperAdd_left_comm (G₁ (u₂, x₂)), ← EReal.upperAdd_assoc]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x₂ ↦ le_iInf fun x₁ ↦ ?_
    exact (iInf_le _ (x₁, x₂)).trans_eq (hrearr x₁ x₂)
  · refine le_iInf fun ⟨x₁, x₂⟩ ↦ ?_
    exact (iInf_le _ x₂).trans ((iInf_le _ x₁).trans_eq (hrearr x₁ x₂).symm)

/-- Graph indicator convex bifunction of a linear map `A : U →ₗ[ℝ] X`. -/
noncomputable def ofLinear (A : U →ₗ[ℝ] X) : ConvexBifunction U X :=
  ofConvexRel (R := {p : U × X | p.2 = A p.1}) (by
    rintro ⟨u₁, x₁⟩ h₁ ⟨u₂, x₂⟩ h₂ a b _ _ _
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at h₁ h₂ ⊢
    rw [map_add, map_smul, map_smul, h₁, h₂])

theorem ofLinear_apply (A : U →ₗ[ℝ] X) (u : U) (x : X) :
    ofLinear A (u, x) = by classical exact if x = A u then (0 : EReal) else ⊤ := by
  rfl

@[simp]
theorem ofLinear_id : ofLinear (LinearMap.id : X →ₗ[ℝ] X) = id X := by
  ext ⟨x, y⟩
  simp only [ofLinear_apply, id_apply, LinearMap.id_coe, _root_.id]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

@[simp]
theorem ofLinear_comp (A₂ : X →ₗ[ℝ] Y) (A₁ : U →ₗ[ℝ] X) :
    (ofLinear A₂).comp (ofLinear A₁) = ofLinear (A₂.comp A₁) := by
  ext ⟨u, y⟩
  rw [comp_apply, ofLinear_apply]
  classical
  by_cases hy : y = (A₂.comp A₁) u
  · rw [ite_eq_left hy]
    refine le_antisymm ((iInf_le _ (A₁ u)).trans ?_) ?_
    · rw [ofLinear_apply, ofLinear_apply, ite_eq_left rfl,
        ite_eq_left (show y = A₂ (A₁ u) from hy), EReal.zero_upperAdd]
    · refine le_iInf fun x ↦ ?_
      rw [ofLinear_apply, ofLinear_apply]
      split_ifs <;> simp
  · rw [ite_eq_right hy]
    refine le_antisymm le_top (le_iInf fun x ↦ ?_)
    rw [ofLinear_apply, ofLinear_apply]
    by_cases hx : x = A₁ u
    · subst hx
      rw [ite_eq_left rfl, ite_eq_right (show y ≠ A₂ (A₁ u) from hy), EReal.zero_upperAdd]
    · rw [ite_eq_right hx, EReal.top_upperAdd]

theorem ofLinear_equiv_comp (e : X ≃ₗ[ℝ] Y) (F : ConvexBifunction U X) :
    (ofLinear e.toLinearMap).comp F = F.congr (LinearEquiv.refl ℝ U) e := by
  ext ⟨u, y⟩
  rw [comp_apply, congr_apply]
  refine le_antisymm ((iInf_le _ (e.symm y)).trans ?_) ?_
  · rw [ofLinear_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
    simp [LinearEquiv.refl_symm]
  · refine le_iInf fun x ↦ ?_
    rw [ofLinear_apply, LinearEquiv.coe_coe]
    classical
    by_cases h : y = e x
    · subst h; simp [LinearEquiv.refl_symm]
    · simp [h]

theorem comp_ofLinear_equiv (G : ConvexBifunction X Y) (e : U ≃ₗ[ℝ] X) :
    G.comp (ofLinear e.toLinearMap) = G.congr e.symm (LinearEquiv.refl ℝ Y) := by
  ext ⟨u, y⟩
  rw [comp_apply, congr_apply]
  refine le_antisymm ((iInf_le _ (e u)).trans ?_) ?_
  · rw [ofLinear_apply, LinearEquiv.coe_coe]
    simp [LinearEquiv.refl_symm]
  · refine le_iInf fun x ↦ ?_
    rw [ofLinear_apply, LinearEquiv.coe_coe]
    classical
    by_cases h : x = e u
    · subst h; simp [LinearEquiv.refl_symm]
    · simp [h]

theorem ofLinear_prodMap {U₁ X₁ U₂ X₂ : Type*}
    [AddCommMonoid U₁] [Module ℝ U₁] [AddCommMonoid X₁] [Module ℝ X₁]
    [AddCommMonoid U₂] [Module ℝ U₂] [AddCommMonoid X₂] [Module ℝ X₂]
    (A₁ : U₁ →ₗ[ℝ] X₁) (A₂ : U₂ →ₗ[ℝ] X₂) :
    (ofLinear A₁).prodSum (ofLinear A₂) = ofLinear (A₁.prodMap A₂) := by
  ext ⟨⟨u₁, u₂⟩, ⟨x₁, x₂⟩⟩
  simp only [prodSum_apply, ofLinear_apply, LinearMap.prodMap_apply]
  classical
  by_cases h₁ : x₁ = A₁ u₁ <;> by_cases h₂ : x₂ = A₂ u₂ <;> simp [h₁, h₂]

/-- Graph indicator convex bifunction of an affine map `f : U →ᵃ[ℝ] X`. -/
noncomputable def ofAffine {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup X] [Module ℝ X] (f : U →ᵃ[ℝ] X) : ConvexBifunction U X :=
  ofConvexRel (R := Set.range fun u : U ↦ (u, f u)) (by
    rintro ⟨u₁, x₁⟩ ⟨u₁', h₁⟩ ⟨u₂, x₂⟩ ⟨u₂', h₂⟩ a b _ _ hab
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl⟩
    refine ⟨a • u₁' + b • u₂', ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, true_and]
    have hcomb : a • u₁' + b • u₂' = AffineMap.lineMap u₂' u₁' a := by
      rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]
    have hcombx : a • f u₁' + b • f u₂' = AffineMap.lineMap (f u₂') (f u₁') a := by
      rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]
    rw [hcomb, hcombx, AffineMap.apply_lineMap])

theorem ofAffine_def {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup X] [Module ℝ X] (f : U →ᵃ[ℝ] X) :
    ⇑(ofAffine f) = fun p ↦ VariationalAnalysis.charIndicator (Set.range fun u ↦ (u, f u)) p := by
  rfl

theorem ofAffine_apply {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup X] [Module ℝ X] (f : U →ᵃ[ℝ] X) (u : U) (x : X) :
    ofAffine f (u, x) = by classical exact if x = f u then (0 : EReal) else ⊤ := by
  classical
  change VariationalAnalysis.charIndicator (Set.range fun z ↦ (z, f z)) (u, x) = _
  by_cases h : x = f u
  · have hmem : (u, x) ∈ Set.range fun z ↦ (z, f z) := ⟨u, Prod.ext rfl h.symm⟩
    rw [VariationalAnalysis.charIndicator_of_mem hmem, ite_eq_left h]
  · rw [VariationalAnalysis.charIndicator_of_notMem, ite_eq_right h]
    rintro ⟨z, hz⟩
    simp only [Prod.mk.injEq] at hz
    exact h (hz.2.symm.trans (congrArg f hz.1))

/-- Composition of convex relations in `RelCat` is convex. -/
theorem convex_relComp.{u} {U X Y : Type u}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y]
    {R : CategoryTheory.RelCat.Hom U X} {S : CategoryTheory.RelCat.Hom X Y}
    (hR : Convex ℝ R.rel) (hS : Convex ℝ S.rel) :
    Convex ℝ (CategoryTheory.CategoryStruct.comp (obj := CategoryTheory.RelCat) R S).rel := by
  rintro ⟨u₁, y₁⟩ ⟨x₁, hx₁R, hx₁S⟩ ⟨u₂, y₂⟩ ⟨x₂, hx₂R, hx₂S⟩ a b ha hb hab
  exact ⟨a • x₁ + b • x₂, hR hx₁R hx₂R ha hb hab, hS hx₁S hx₂S ha hb hab⟩

theorem ofConvexRel_comp.{u} {U X Y : Type u}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y]
    {R : CategoryTheory.RelCat.Hom U X} {S : CategoryTheory.RelCat.Hom X Y}
    (hR : Convex ℝ R.rel) (hS : Convex ℝ S.rel) :
    (ofConvexRel hS).comp (ofConvexRel hR) = ofConvexRel (convex_relComp hR hS) := by
  ext ⟨u, y⟩
  rw [comp_apply, ofConvexRel_apply]
  by_cases h : (u, y) ∈ (CategoryTheory.CategoryStruct.comp (obj := CategoryTheory.RelCat) R S).rel
  · rw [VariationalAnalysis.charIndicator_of_mem h]
    obtain ⟨x, hxR, hxS⟩ := h
    refine le_antisymm ((iInf_le _ x).trans ?_) ?_
    · rw [ofConvexRel_apply, ofConvexRel_apply,
        VariationalAnalysis.charIndicator_of_mem hxR,
        VariationalAnalysis.charIndicator_of_mem hxS, EReal.zero_upperAdd]
    · refine le_iInf fun x' ↦ ?_
      rw [ofConvexRel_apply, ofConvexRel_apply]
      by_cases h1 : (u, x') ∈ R.rel <;> by_cases h2 : (x', y) ∈ S.rel <;> simp [h1, h2]
  · rw [VariationalAnalysis.charIndicator_of_notMem h]
    refine le_antisymm le_top (le_iInf fun x' ↦ ?_)
    rw [ofConvexRel_apply, ofConvexRel_apply]
    by_cases h1 : (u, x') ∈ R.rel
    · have h2 : (x', y) ∉ S.rel := fun h2 ↦ h ⟨x', h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- Perturbed feasible set of a parameterized convex program with inequality constraints `fIneq`
and affine equality constraints `fEq`. -/
def programFeasibleSet {X : Type*} [AddCommGroup X] [Module ℝ X] {r s : ℕ}
    (fIneq : Fin r → X → EReal) (fEq : Fin s → (X →ᵃ[ℝ] ℝ))
    (uIneq : Fin r → ℝ) (uEq : Fin s → ℝ) : Set X :=
  {x | (∀ i : Fin r, fIneq i x ≤ (uIneq i : EReal)) ∧ (∀ j : Fin s, fEq j x = uEq j)}

@[simp]
theorem mem_programFeasibleSet {X : Type*} [AddCommGroup X] [Module ℝ X] {r s : ℕ}
    (fIneq : Fin r → X → EReal) (fEq : Fin s → (X →ᵃ[ℝ] ℝ))
    (uIneq : Fin r → ℝ) (uEq : Fin s → ℝ) (x : X) :
    x ∈ programFeasibleSet fIneq fEq uIneq uEq ↔
      (∀ i : Fin r, fIneq i x ≤ (uIneq i : EReal)) ∧ (∀ j : Fin s, fEq j x = uEq j) := by
  rfl

/-- Convex bifunction associated to a parameterized convex program. -/
noncomputable def ofConvexProgram {X : Type*} [AddCommGroup X] [Module ℝ X] {r s : ℕ}
    (f₀ : X → EReal) (hf₀ : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : Fin r → X → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : X × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : Fin s → (X →ᵃ[ℝ] ℝ)) :
    ConvexBifunction ((Fin r → ℝ) × (Fin s → ℝ)) X where
  toFun p :=
    EReal.upperAdd (f₀ p.2)
      (VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq p.1.1 p.1.2) p.2)
  convex_epigraph := by
    let U := (Fin r → ℝ) × (Fin s → ℝ)
    have hf₀' : Convex ℝ {q : (U × X) × ℝ | f₀ q.1.2 ≤ (q.2 : EReal)} := by
      rintro ⟨⟨u₁, x₁⟩, t₁⟩ h₁ ⟨⟨u₂, x₂⟩, t₂⟩ h₂ a b ha hb hab
      exact hf₀ (x := (x₁, t₁)) h₁ (y := (x₂, t₂)) h₂ ha hb hab
    have hfeas : Convex ℝ {p : U × X | p.2 ∈ programFeasibleSet fIneq fEq p.1.1 p.1.2} := by
      rintro ⟨⟨ui₁, ue₁⟩, x₁⟩ ⟨hi₁, he₁⟩ ⟨⟨ui₂, ue₂⟩, x₂⟩ ⟨hi₂, he₂⟩ a b ha hb hab
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · exact hfIneq i (x := (x₁, ui₁ i)) (hi₁ i) (y := (x₂, ui₂ i)) (hi₂ i) ha hb hab
      · change fEq j (a • x₁ + b • x₂) = a * ue₁ j + b * ue₂ j
        have hcomb : a • x₁ + b • x₂ = AffineMap.lineMap x₂ x₁ a := by
          rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]
        rw [hcomb, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, he₁ j, he₂ j,
          show 1 - a = b by linarith, smul_eq_mul, smul_eq_mul, add_comm]
    have hInd : Convex ℝ {q : (U × X) × ℝ |
        VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq q.1.1.1 q.1.1.2) q.1.2 ≤
          (q.2 : EReal)} :=
      (ofConvexRel hfeas).convex_epigraph
    exact EReal.convex_epigraph_upperAdd
      (f := fun q : U × X ↦ f₀ q.2)
      (g := fun q : U × X ↦
        VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq q.1.1 q.1.2) q.2)
      hf₀' hInd

theorem ofConvexProgram_apply {X : Type*} [AddCommGroup X] [Module ℝ X] {r s : ℕ}
    (f₀ : X → EReal) (hf₀ : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : Fin r → X → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : X × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : Fin s → (X →ᵃ[ℝ] ℝ))
    (uIneq : Fin r → ℝ) (uEq : Fin s → ℝ) (x : X) :
    ofConvexProgram f₀ hf₀ fIneq hfIneq fEq ((uIneq, uEq), x) =
      EReal.upperAdd (f₀ x)
        (VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq uIneq uEq) x) := by
  rfl

/-- Diagonal duplication convex bifunction `X ⇸ X × X` enforcing `x = x₁ ∧ x = x₂`. -/
noncomputable def duplicate (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    ConvexBifunction X (X × X) :=
  ofConvexRel (R := {p : X × (X × X) | p.1 = p.2.1 ∧ p.1 = p.2.2}) (by
    rintro ⟨x₁, ⟨y₁, z₁⟩⟩ ⟨h₁, h₁'⟩ ⟨x₂, ⟨y₂, z₂⟩⟩ ⟨h₂, h₂'⟩ a b _ _ _
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at h₁ h₁' h₂ h₂' ⊢
    exact ⟨by rw [h₁, h₂], by rw [h₁', h₂']⟩)

theorem duplicate_apply (x x₁ x₂ : X) :
    duplicate X (x, (x₁, x₂)) =
      by classical exact if x = x₁ ∧ x = x₂ then (0 : EReal) else ⊤ := by
  classical
  change VariationalAnalysis.charIndicator {p : X × (X × X) | p.1 = p.2.1 ∧ p.1 = p.2.2}
      (x, (x₁, x₂)) = _
  by_cases h : x = x₁ ∧ x = x₂
  · rw [VariationalAnalysis.charIndicator_of_mem h, ite_eq_left h]
  · rw [VariationalAnalysis.charIndicator_of_notMem h, ite_eq_right h]

/-- Diagonal merge convex bifunction `X × X ⇸ X` enforcing `x = x₁ ∧ x = x₂`. -/
noncomputable def merge (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    ConvexBifunction (X × X) X :=
  ofConvexRel (R := {p : (X × X) × X | p.2 = p.1.1 ∧ p.2 = p.1.2}) (by
    rintro ⟨⟨y₁, z₁⟩, x₁⟩ ⟨h₁, h₁'⟩ ⟨⟨y₂, z₂⟩, x₂⟩ ⟨h₂, h₂'⟩ a b _ _ _
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at h₁ h₁' h₂ h₂' ⊢
    exact ⟨by rw [h₁, h₂], by rw [h₁', h₂']⟩)

theorem merge_apply (x₁ x₂ x : X) :
    merge X ((x₁, x₂), x) =
      by classical exact if x = x₁ ∧ x = x₂ then (0 : EReal) else ⊤ := by
  classical
  change VariationalAnalysis.charIndicator {p : (X × X) × X | p.2 = p.1.1 ∧ p.2 = p.1.2}
      ((x₁, x₂), x) = _
  by_cases h : x = x₁ ∧ x = x₂
  · rw [VariationalAnalysis.charIndicator_of_mem h, ite_eq_left h]
  · rw [VariationalAnalysis.charIndicator_of_notMem h, ite_eq_right h]

@[simp]
theorem merge_comp_duplicate (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    (merge X).comp (duplicate X) = id X := by
  ext ⟨x, y⟩
  rw [comp_apply, id_apply]
  classical
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    refine le_antisymm ((iInf_le _ (x, x)).trans ?_) ?_
    · rw [duplicate_apply, merge_apply, ite_eq_left (And.intro rfl rfl), EReal.zero_upperAdd]
    · refine le_iInf fun ⟨z₁, z₂⟩ ↦ ?_
      rw [duplicate_apply, merge_apply]
      split_ifs <;> simp
  · rw [ite_eq_right hxy]
    refine le_antisymm le_top (le_iInf fun ⟨z₁, z₂⟩ ↦ ?_)
    rw [duplicate_apply, merge_apply]
    by_cases h1 : x = z₁ ∧ x = z₂
    · have h2 : ¬(y = z₁ ∧ y = z₂) := fun ⟨hy1, _⟩ ↦ hxy (h1.1.trans hy1.symm)
      rw [ite_eq_left h1, ite_eq_right h2, EReal.zero_upperAdd]
    · rw [ite_eq_right h1, EReal.top_upperAdd]

end Basic

end ConvexBifunction

end Optimization
