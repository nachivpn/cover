{-# OPTIONS --safe #-}

module Instances.LatLog.STPC.Moderate.AltCompleteness where

open import Instances.LatLog.STPC.Calculus

open import Function using (_∘_)
open import Data.Empty using (⊥ ; ⊥-elim)
open import Data.Unit using (⊤ ; tt)
open import Data.Sum using (_⊎_ ; inj₁ ; inj₂)
open import Data.Product
  using (Σ ; ∃ ; ∃₂ ; _,_ ; -,_ ; proj₁ ; proj₂ ; uncurry) renaming (_×_  to  _×′_)
open import Relation.Binary.PropositionalEquality using (_≡_)
  renaming (refl to ≡-refl ; sym to ≡-sym ; trans to ≡-trans
  ; cong to ≡-cong ; cong₂ to ≡-cong₂ ; subst to ≡-subst)
open import Relation.Binary.PropositionalEquality.Properties
  using () renaming (isEquivalence to ≡-equiv)
open import Instances.LatLog.STPC.Moderate.Conversion
open import Instances.LatLog.STPC.Moderate.Semantics.Categorical

open import Family.Base Ctx
open import Family.CartesianClosure Ctx
open import Family.Cocartesian Ctx

--------------------------------
-- Base interaction structure --
--------------------------------

open import Family.InteractionSystem Ctx
open import Family.Monad Ctx

data ℙ : Ctx → Set where
  abort : Γ ⊢ 𝟘 → ℙ Γ
  match : Γ ⊢ (a + b) → ℙ Γ

ℝ : ℙ Γ → Set
ℝ (abort t) = ⊥
ℝ (match t) = ⊤ ⊎ ⊤

𝕟 : (p : ℙ Γ) → ℝ p → Ctx
𝕟 (match {Γ} {a} {b} x) (inj₁ _) = [] `, a
𝕟 (match {Γ} {a} {b} x) (inj₂ _) = [] `, b

ℐ : IntStr
ℐ = record { ℙ = ℙ ; ℝ = ℝ ; 𝕟 = 𝕟 }

-----------------
-- Cover monad --
-----------------

open FreeMonad ℐ
  using (kleisliTriple)
  renaming (T-Fam to K ; _T-≋_ to _K-≋_)

open K ; open _K-≋_

open KleisliTripleProperties kleisliTriple
  using ()
  renaming (T to 𝒦 ; T₀ to 𝒦' ; T₁ to 𝒦-map ; point to 𝒦-point ; join to 𝒦-join)

open import Algebra.Lib
open import Algebra.Category 𝒦
  using (Algebra ; arr)
open import Algebra.Model Atom
  using (STPCModel ; MonadAlgebraModel ;_∼)

------------------------
-- Model construction --
------------------------

Tm' : Ty → Psh
Tm' a = record
  { Fam     = λ Γ → Tm Γ a
  ; _≋_     = _≡_
  ; ≋-equiv = λ _ → ≡-equiv
  }

open _→̇_

collect' : 𝒦' (Tm' a) →̇ Tm' a
collect' .fun (return t)
  = t
collect' .fun (branch (abort t) _)
  = abort t
collect' .fun (branch (match t) h)
  = match t (collect' .apply (h (inj₁ tt))) (collect' .apply (h (inj₂ tt)))
collect' .pres-≋ (return t)
  = t
collect' .pres-≋ (branch (abort t) h)
  = ≡-refl
collect' .pres-≋ (branch (match t) h)
  = ≡-cong₂ (match t)
    (collect' .pres-≋ (h (inj₁ tt)))
    (collect' .pres-≋ (h (inj₂ tt)))

Tm₊ : Ty → Algebra
Tm₊ a = record
  { A        = Tm' a
  ; action   = collect'
  ; commute  = proof-≈̇ collect'-commute
  ; identity = proof-≈̇ (λ {w} _ → ≡-refl)
  }
  where
  collect'-commute : (m : K (𝒦' (Tm' a)) Γ)
    → (collect' ∘' 𝒦-map collect') .apply m ≡ (collect' ∘' 𝒦-join) .apply m
  collect'-commute (return x)
    = ≡-refl
  collect'-commute (branch (abort t) x)
    = ≡-refl
  collect'-commute (branch (match t) h)
    = ≡-cong₂ (match t)
        (collect'-commute (h (inj₁ tt)))
        (collect'-commute (h (inj₂ tt)))

𝒩 : MonadAlgebraModel _
𝒩 = record
  { 𝒞 = 𝒲̂
  ; T = 𝒦
  ; cartesian = 𝒲̂-cartesian
  ; cocartesian = 𝒲̂-cocartesian
  ; Vι = Tm₊ ∘ 𝕡
  }

𝒩∼ : STPCModel _
𝒩∼ = 𝒩 ∼

open Algebra renaming (A to ∣_∣ ; action to localize)
open Interpretation 𝒩∼ using (⟦_⟧ ; ⟦_⟧ᶜ ; eval)

---------------------
-- Residualization --
---------------------

unitTm' : ⊤' →̇ Tm' 𝟙
unitTm' .fun    = λ _ → unit
unitTm' .pres-≋ = λ _ → ≡-refl

pairTm' : Tm' a ×' Tm' b →̇ Tm' (a × b)
pairTm' .fun    (elem (t , u))  = pair t u
pairTm' .pres-≋ (proof (p , q)) = ≡-cong₂ pair p q

inlTm' : Tm' a →̇ Tm' (a + b)
inlTm' .fun    = inl
inlTm' .pres-≋ = ≡-cong inl

inrTm' : Tm' b →̇ Tm' (a + b)
inrTm' .fun    = inr
inrTm' .pres-≋ = ≡-cong inr

fstTm' : Tm' (a × b) →̇ Tm' a
fstTm' .fun    = fst
fstTm' .pres-≋ = ≡-cong fst

sndTm' : Tm' (a × b) →̇ Tm' b
sndTm' .fun    = snd
sndTm' .pres-≋ = ≡-cong snd

𝟘-register' : Tm' 𝟘 →̇ 𝒦' ⊥'
𝟘-register' .fun    t      = branch (abort t) λ ()
𝟘-register' .pres-≋ ≡-refl = branch (abort _) λ ()

+-register' : Tm' (a + b) →̇ 𝒦' (Tm' a ⊎' Tm' b)
+-register' .fun    t = branch (match t) (λ
  { (inj₁ _) → return (inj₁ (var zero))
  ; (inj₂ _) → return (inj₂ (var zero))
  })
+-register' .pres-≋ ≡-refl = branch (match _) λ
  { (inj₁ _) → return (inj₁ ≡-refl)
  ; (inj₂ _) → return (inj₂ ≡-refl)
  }
  
reify : ∀ a → ∣ ⟦ a ⟧ ∣ →̇ Tm' a
reify (𝕡 x)   = id'
reify 𝟙       = unitTm'
reify 𝟘       = Tm₊ 𝟘 .localize ∘' 𝒦-map abort'
reify (a × b) = pairTm' ∘' (reify a ×'-map reify b)
reify (a + b) = Tm₊ (a + b) .localize ∘' 𝒦-map [ inlTm' ∘' reify a , inrTm' ∘' reify b ]'

reflect : ∀ a → Tm' a →̇ ∣ ⟦ a ⟧ ∣
reflect (𝕡 x)   = id'
reflect 𝟙       = unit'
reflect 𝟘       = 𝟘-register'
reflect (a × b) = ⟨ reflect a ∘' fstTm' , reflect b ∘' sndTm' ⟩'
reflect (a + b) = 𝒦-map [ inj₁' ∘' reflect a , inj₂' ∘' reflect b ]' ∘' +-register'

-------------------
-- Normalization --
-------------------

Sub' : Ctx → Psh
Sub' Δ = record
  { Fam     = λ Γ → Sub Γ Δ
  ; _≋_     = _≡_
  ; ≋-equiv = λ _ → ≡-equiv
  }

reflectSub : Sub' Δ →̇ ∣ ⟦ Δ ⟧ᶜ ∣
reflectSub .fun []       = tt
reflectSub .fun (s `, t) = elem (reflectSub .apply s , reflect _ .apply t)
reflectSub {Δ} .pres-≋ ≡-refl = ≋[  ∣ ⟦ Δ ⟧ᶜ ∣ ]-refl

quot : ∣ ⟦ Γ ⟧ᶜ ∣ →̇ ∣ ⟦ a ⟧ ∣ → Γ ⊢ a
quot {Γ} {a} f = reify a .apply ((f ∘' reflectSub) .apply idˢ[ Γ ])

norm : Γ ⊢ a → Γ ⊢ a
norm t = quot (eval t .arr)

-----------------------
-- Correctness (WIP) --
-----------------------

Tm'/≈ : Ty → Psh
Tm'/≈ a = record
  { Fam     = λ Γ → Tm Γ a
  ; _≋_     = _≈_
  ; ≋-equiv = λ _ → ≈-is-equiv
  }

emb' : Tm' a →̇ Tm'/≈ a
emb' .fun    t    = t
emb' .pres-≋ t≡t' = ≡-to-≈ t≡t'

yoga : (a : Ty) → emb' ≈̇ emb' ∘' reify a ∘' reflect a
yoga a = proof-≈̇ (yoga′ a)
  where
  yoga′ : (a : Ty) → (n : Γ ⊢ a)
    → n ≈ reify a .apply (reflect a .apply n)
  yoga′ (𝕡 x) n   = ≈-refl
  yoga′ 𝟙 n       = exp-𝟙 n
  yoga′ 𝟘 n       = exp-𝟘 n
  yoga′ (a × b) n = ≈-trans
    (exp-× n)
    (con-pair (yoga′ a (fst n)) (yoga′ b (snd n)))
  yoga′ (a + b) n = ≈-trans
    (exp-+ n)
    (con-match ≈-refl (con-inl (yoga′ a (var zero)))
    (con-inr (yoga′ b (var zero))))
