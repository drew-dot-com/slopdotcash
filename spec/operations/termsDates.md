# Terms dates before a release

The version of a set of card or maintainer terms is the day it was released. A
project that accepts is stored under that version for good, and a new version
asks every project again. So a placeholder, or any date that still lies ahead,
must never reach the site.

## Story: Release terms only once their date has come

> As a maintainer who accepts terms, I want their date to be the real one, so
> that I am not asked twice and my acceptance means what it says.

### A release stops while the date of any card or maintainer terms still lies ahead

Before it changes anything, on staging and on production, a
[release](./release.md) compares each date with today in UTC. It reads the dates
of the [card terms](../cards/charges.md) and of the [maintainer and deposit
terms](../cards/shares.md) from their own specs. The check is part of publishing
itself and not a test, so a release that skips the tests cannot skip it. To change
a date, edit it in its spec, run `pnpm gen` and `node formal/catalog.ts`, and
commit the catalog with it.

```quint
import charges as C from "../cards/charges"
import shares as S from "../cards/shares"
pure val termsDates: List[str] = List(C::termsVersion, S::maintainerTermsVersion, S::depositTermsVersion)
pure def termsMayShip(daysAhead: int): bool = daysAhead <= 0
pure def lawTermsDatedAheadNeverShip(daysAhead: int): bool = daysAhead > 0 implies not(termsMayShip(daysAhead))
pure val daysAheadValues = Set(-1, 0, 1, 26000)
```
