# Whist tournaments for 97, 449, 577, 641, 1409 and 3329 players

In a triplewhist tournament for p players there are p rounds. In each round everybody but one plays, four to a table, two against two. After all rounds every two players have been partners exactly once and opponents exactly twice: once in the seats North and East or South and West, and once in the seats North and West or South and East. It is *ordered* if, of the two times when x and y are opponents, x sits North-South once and East-West once. It is *Z-cyclic* if round j is round 0 with j added to every player, modulo p.

S. Costa, N. J. Finizio and C. Teixeira showed in 2010 (J. Combin. Math. Combin. Comput. 72, 33–48) that Z-cyclic ordered triplewhist tournaments exist for large families of primes p, and left nine primes open: 97, 193, 257, 449, 577, 641, 769, 1409, 3329.

**Theorem.** They exist for p = 97, 449, 577, 641, 1409 and 3329.

Three of the nine stay open: 193, 257 and 769.

    python3 verify.py            plays the first five out, round by round, and checks the definition; a few seconds
    python3 verify.py all        with p = 3329, a minute or two

Round 0 for 97 players has 24 tables. These eight, and their products with 35 and 35² = 61 modulo 97, are all of them (North, East, South, West):

    94 27 30 62     39 35 70 73     46 67 26 86     71 9 56 41
    79 65 83 81     40 16 32 50     82 14 59 31     38 54 45 52

The other five are in `tournaments.json`: a few tables, a multiplier and the number of copies. They were found by computer search among rounds with such a symmetry. A failed search for 193 proves nothing.

## What was known

The literature since 2010 that we could read still lists all nine primes as open: E. Rudasill's thesis, *Advances in Z-cyclic whist and triplewhist tournaments* ([2014](https://doi.org/10.23860/diss-4299)), and N. J. Finizio and E. Rudasill, Bull. Inst. Combin. Appl. 73 (2015). We searched zbMATH, Crossref, DataCite, Zenodo and the web on 25 December 2026; arXiv and OpenAlex answered only in part, and we could not open Abel and Ge, J. Combin. Des. 17 (2009). If you know an earlier construction, please open an issue.

Found with Gemini 4, checked by a separate program of Claude Opus 5.5. No mathematician has refereed it.
