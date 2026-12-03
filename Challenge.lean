module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Arxiv261127153

open Filter MeasureTheory Set Topology

/-! ## Section 1. Core Definitions and Endpoint Lorentz Banach Spaces -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1) ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

/-- Decreasing rearrangement `f*(t) = inf {s ≥ 0 : μ {x | s < ‖f x‖} ≤ t}` in `ENNReal`. -/
noncomputable def decreasingRearrangement {α 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝕜]
    (μ : Measure α) (f : α → 𝕜) (t : ℝ) : ENNReal :=
  sInf {s : ENNReal | μ {x : α | s < (‖f x‖₊ : ENNReal)} ≤ ENNReal.ofReal t}

/-- The Lorentz `(p, q)` quasi-norm `‖f‖_{p,q} = (∫_{t > 0} (t^{1/p} f*(t))^q dt / t)^{1/q}` in
`ENNReal`. For `μ = volume.restrict (Ioo 0 1)`, `f*(t) = 0` for `t ≥ 1`, recovering the integral
over `(0, 1)`. -/
noncomputable def eLorentzNorm {α 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝕜]
    (μ : Measure α) (p q : ℝ) (f : α → 𝕜) : ENNReal :=
  (∫⁻ t in Ioi (0 : ℝ),
    (ENNReal.ofReal (t ^ (1 / p)) * decreasingRearrangement μ f t) ^ q /
      ENNReal.ofReal t) ^ (1 / q)

/-- A `𝕜`-normed space `E` is a model of the Lorentz space `L_{p,q}(μ; 𝕜)` if it identifies
linearly with the space of `μ`-a.e. equivalence classes of finite `eLorentzNorm μ p q`, with norm
equivalent to `eLorentzNorm μ p q`. -/
def IsLorentzSpace {α : Type*} [MeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure α) (p q : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ (T : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) (c C : ℝ),
    0 < c ∧ 0 < C ∧ Function.Injective T ∧
    (∀ g : α →ₘ[μ] 𝕜, (∃ x : E, T x = g) ↔ eLorentzNorm μ p q g < ⊤) ∧
    ∀ x : E,
      ENNReal.ofReal (c * ‖x‖) ≤ eLorentzNorm μ p q (T x) ∧
      eLorentzNorm μ p q (T x) ≤ ENNReal.ofReal (C * ‖x‖)

/-- Existence of a bounded `𝕜`-linear isomorphic embedding `T : E →L[𝕜] F` (`c ‖x‖ ≤ ‖T x‖`). -/
def IsomorphicallyEmbeds (𝕜 : Type*) [RCLike 𝕜] (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] : Prop :=
  ∃ (T : E →L[𝕜] F) (c : ℝ), 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x‖

/-- `E` embeds as a complemented `𝕜`-Banach subspace of `F` (`R ∘ J = id_E`). -/
def IsComplementedSubspace (𝕜 : Type*) [RCLike 𝕜] (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] : Prop :=
  ∃ (J : E →L[𝕜] F) (R : F →L[𝕜] E), ∀ x : E, R (J x) = x

/-- A `𝕜`-Banach space `X` is an `ℓ₁`-FDD factor if `X ≅ (⨁_{n : ℕ} F_n)_{ℓ₁}` for a sequence of
finite-dimensional nontrivial `𝕜`-normed spaces `F_n` (with no uniform bound on `dim_𝕜 F_n` or
their Banach-Mazur geometry). -/
def IsL1FDD.{u} (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ (F : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (F n))
    (_ : ∀ n, NormedSpace 𝕜 (F n)),
    (∀ n, FiniteDimensional 𝕜 (F n)) ∧
    (∀ n, Nontrivial (F n)) ∧
    Nonempty (X ≃L[𝕜] lp F 1)

/-- A `𝕜`-Banach space `X` belongs to the stabilization class `𝒞` if `X` embeds as a complemented
subspace of an `ℓ₁`-direct sum `(⨁_{n : ℕ} F_n)_{ℓ₁}` of finite-dimensional `𝕜`-normed spaces. -/
def IsInStabilizationClass.{u} (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ (F : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (F n))
    (_ : ∀ n, NormedSpace 𝕜 (F n)),
    (∀ n, FiniteDimensional 𝕜 (F n)) ∧
    IsComplementedSubspace 𝕜 X (lp F 1)

/-- A `𝕜`-Banach space `P` is a completed projective tensor product `E ⊗̂_π F` if it admits a
contractive `𝕜`-bilinear map `ι : E →L[𝕜] F →L[𝕜] P` with the isometric universal property for
bounded `𝕜`-bilinear maps into arbitrary `𝕜`-Banach spaces `G`. -/
def IsProjectiveTensor.{u} (𝕜 : Type*) [RCLike 𝕜] (E F P : Type u)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P] : Prop :=
  ∃ ι : E →L[𝕜] F →L[𝕜] P,
    (∀ x y, ‖ι x y‖ ≤ ‖x‖ * ‖y‖) ∧
    ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
      (B : E →L[𝕜] F →L[𝕜] G),
      (∃! L : P →L[𝕜] G, ∀ x y, L (ι x y) = B x y) ∧
      ∀ L : P →L[𝕜] G, (∀ x y, L (ι x y) = B x y) → ‖L‖ ≤ ‖B‖

/-- The nonatomic part `Ω \ {ω | 0 < μ {ω}}` of a measure `μ` has strictly positive measure. -/
def HasPositiveNonatomicPart {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  0 < μ {ω : Ω | μ {ω} = 0}

theorem exists_isLorentzSpace_one.{u} {α : Type u} [MeasurableSpace α] (𝕜 : Type u) [RCLike 𝕜]
 (μ : Measure α) {p : ℝ} (hp : 1 ≤ p) :
 ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
  CompleteSpace E ∧ IsLorentzSpace 𝕜 μ p 1 E := by
  sorry

theorem exists_isProjectiveTensor.{u} (𝕜 : Type*) [RCLike 𝕜] (E F : Type u) [NormedAddCommGroup E]
 [NormedSpace 𝕜 E] [CompleteSpace E]
 [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
 ∃ (P : Type u) (_ : NormedAddCommGroup P) (_ : NormedSpace 𝕜 P) (hC : CompleteSpace P),
  @IsProjectiveTensor 𝕜 _ E F P _ _ _ _ _ _ _ _ hC :=
  by sorry

theorem stabilizationClass_nonembedding.{u} (𝕜 : Type u) [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
 (A B X Y P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
 [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 (hX : IsInStabilizationClass 𝕜 X) [Nontrivial Y]
 (hP : IsProjectiveTensor 𝕜 A Y P) (hQ : IsProjectiveTensor 𝕜 B X Q) :
 ¬ IsomorphicallyEmbeds 𝕜 P Q := by
  sorry

theorem arxiv_2611_27153 (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (hp : 1 < p) (A B X Y P Q : Type)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
 [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 (hX : IsL1FDD 𝕜 X) [Nontrivial Y]
 (hP : IsProjectiveTensor 𝕜 A Y P) (hQ : IsProjectiveTensor 𝕜 B X Q) :
 ¬ IsomorphicallyEmbeds 𝕜 P Q := by
  sorry

theorem base_lorentz_nonembedding (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) (A B : Type*)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 unitIntervalMeasure p 1 B) :
 ¬ IsomorphicallyEmbeds 𝕜 A B :=
  by sorry

theorem finiteBlock_l1Sum_nonembedding (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) (A : Type*)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 (F : ℕ → Type*) [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace 𝕜 (F n)]
 [∀ n, CompleteSpace (F n)]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hF : ∀ n, IsLorentzSpace 𝕜 (Measure.count : Measure (Fin (n + 1))) p 1 (F n)) :
 ¬ IsomorphicallyEmbeds 𝕜 A (lp F 1) :=
  by sorry

theorem scalar_L1_nonembedding_superquadratic.{u} {Ω : Type u} [MeasurableSpace Ω] (𝕜 : Type u)
 [RCLike 𝕜] (μ : Measure Ω) {p : ℝ} (hp : 2 < p)
 (A B Y P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 [Nontrivial Y]
 (hP : IsProjectiveTensor 𝕜 A Y P) (hQ : IsProjectiveTensor 𝕜 B (Lp 𝕜 1 μ) Q) :
 ¬ IsomorphicallyEmbeds 𝕜 P Q := by
  sorry

theorem l1_isomorphicallyEmbeds_lorentzSeq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p) (A : Type*)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A) :
 IsomorphicallyEmbeds 𝕜 (lp (fun _ : ℕ => 𝕜) 1) A :=
  by sorry

theorem endpoint_p1_projectiveTensor_embeds.{u} (𝕜 : Type u) [RCLike 𝕜] (A B X P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) 1 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) 1 1 B)
 (hP : IsProjectiveTensor 𝕜 A X P) (hQ : IsProjectiveTensor 𝕜 B X Q) :
 IsomorphicallyEmbeds 𝕜 P Q := by
  sorry

theorem lorentzSeq_isomorphicallyEmbeds_L1 (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp1 : 1 < p)
 (hp2 : p < 2)
 (A : Type*) [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A) :
 IsomorphicallyEmbeds 𝕜 A (Lp 𝕜 1 unitIntervalMeasure) :=
  by sorry

theorem scalar_L1_dichotomy_subquadratic.{u} {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
 (𝕜 : Type u) [RCLike 𝕜] (μ : Measure Ω) [IsProbabilityMeasure μ]
 {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
 (A B P Q : Type u)
 [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
 [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
 [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
 [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
 (hA : IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A)
 (hB : IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B)
 (hP : IsProjectiveTensor 𝕜 A (Lp 𝕜 1 μ) P)
 (hQ : IsProjectiveTensor 𝕜 B (Lp 𝕜 1 μ) Q) :
 IsomorphicallyEmbeds 𝕜 P Q ↔ HasPositiveNonatomicPart μ := by
  sorry

end Arxiv261127153

end
