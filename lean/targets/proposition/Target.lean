import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Basic

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Nonempty G] (R : Type*) [CommRing R]
    (H : Type*) [AddCommGroup H] [Module R H]
    (μ : G × G → G) (ω : G × G → R) (ψ : G × G → H),
    let W : (G → H) →ₗ[R] (G × G → H) :=
      LinearMap.pi fun p => ω p • LinearMap.proj (μ p)
    ψ ∈ LinearMap.range W ↔
      ∀ t : G,
        let F := {p : G × G // μ p = t}
        let a : (F →₀ R) →ₗ[R] R :=
          Finsupp.linearCombination R (fun p : F => ω p.val)
        let b : (F →₀ R) →ₗ[R] H :=
          Finsupp.linearCombination R (fun p : F => ψ p.val)
        let I : Ideal R := LinearMap.range a
        ∃ h : (∀ c : F →₀ R, a c = 0 → b c = 0),
          let α : I →ₗ[R] H :=
            ((LinearMap.ker a).liftQ b
              (fun c hc => LinearMap.mem_ker.mpr (h c (LinearMap.mem_ker.mp hc)))).comp
              a.quotKerEquivRange.symm.toLinearMap
          (Submodule.Quotient.mk α :
            (I →ₗ[R] H) ⧸ LinearMap.range (LinearMap.lcomp R H I.subtype)) = 0
