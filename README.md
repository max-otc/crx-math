# Erdős problems: Lean 4 proofs

Max Guillabert (CRX) and C. Camelo (University of Warwick).

Each folder holds our Lean 4 proof of one result and the files `lake build` needs. Folders under `conditional/` prove the result from the hypothesis named in the source repository. Folders under `partial/` prove part of a route; the problem statement is not proved, and the source repository names the open parts. Statements, hypotheses, credits and prior work: the source repository.

Third-party Lean files are not copied. `fetch-alpoge.sh` downloads L. Alpöge's statement files, pinned in `Alpoge/SHA256SUMS`. OpenAI's openai/math library (Apache-2.0) is pinned in `OAI/SHA256SUMS`, with `OAI/PATCHES.md` where the source repository patches it.

| Problem | Folder | Source repository |
|---|---|---|
| [#52](https://www.erdosproblems.com/52) | [`formalisations/52/`](formalisations/52/) | [max-otc/crx-erdos-52](https://github.com/max-otc/crx-erdos-52) |
| [#137](https://www.erdosproblems.com/137) | [`137/`](137/) | [max-otc/crx-erdos-137](https://github.com/max-otc/crx-erdos-137) |
| [#145](https://www.erdosproblems.com/145) | [`145/`](145/) | [max-otc/crx-erdos-145](https://github.com/max-otc/crx-erdos-145) |
| [#174](https://www.erdosproblems.com/174) | [`174/`](174/) | [max-otc/crx-erdos-174](https://github.com/max-otc/crx-erdos-174) |
| [#208](https://www.erdosproblems.com/208) | [`208/`](208/) | [max-otc/crx-erdos-208](https://github.com/max-otc/crx-erdos-208) |
| [#212](https://www.erdosproblems.com/212) | [`212/`](212/) | [max-otc/crx-erdos-212](https://github.com/max-otc/crx-erdos-212) |
| [#213](https://www.erdosproblems.com/213) | [`partial/213/`](partial/213/) | [max-otc/crx-erdos-213](https://github.com/max-otc/crx-erdos-213) |
| [#291](https://www.erdosproblems.com/291) | [`conditional/291/`](conditional/291/) | [max-otc/crx-erdos-291](https://github.com/max-otc/crx-erdos-291) |
| [#324](https://www.erdosproblems.com/324) | [`conditional/324/`](conditional/324/) | [max-otc/crx-erdos-324](https://github.com/max-otc/crx-erdos-324) |
| [#367](https://www.erdosproblems.com/367) | [`conditional/367/`](conditional/367/) | [max-otc/crx-erdos-367](https://github.com/max-otc/crx-erdos-367) |
| [#373](https://www.erdosproblems.com/373) | [`373/`](373/) | [max-otc/crx-erdos-373](https://github.com/max-otc/crx-erdos-373) |
| [#393](https://www.erdosproblems.com/393) | [`formalisations/393/`](formalisations/393/) | [max-otc/crx-erdos-393](https://github.com/max-otc/crx-erdos-393) |
| [#462](https://www.erdosproblems.com/462) | [`conditional/462/`](conditional/462/) | [max-otc/crx-erdos-462](https://github.com/max-otc/crx-erdos-462) |
| [#507](https://www.erdosproblems.com/507) | [`507/`](507/) | [max-otc/crx-erdos-507](https://github.com/max-otc/crx-erdos-507) |
| [#600](https://www.erdosproblems.com/600) | [`formalisations/600/`](formalisations/600/) | [max-otc/crx-erdos-600](https://github.com/max-otc/crx-erdos-600) |
| [#655](https://www.erdosproblems.com/655) | [`655/`](655/) | [max-otc/crx-erdos-655](https://github.com/max-otc/crx-erdos-655) |
| [#770](https://www.erdosproblems.com/770) | [`770/`](770/) | [max-otc/crx-erdos-770](https://github.com/max-otc/crx-erdos-770) |
| [#782](https://www.erdosproblems.com/782) | [`conditional/782/`](conditional/782/) | [max-otc/crx-erdos-782](https://github.com/max-otc/crx-erdos-782) |
| [#802](https://www.erdosproblems.com/802) | [`802/`](802/) | [max-otc/crx-erdos-802](https://github.com/max-otc/crx-erdos-802) |
| [#881](https://www.erdosproblems.com/881) | [`881/`](881/) | [max-otc/crx-erdos-881](https://github.com/max-otc/crx-erdos-881) |
| [#885](https://www.erdosproblems.com/885) | [`conditional/885/`](conditional/885/) | [max-otc/crx-erdos-885](https://github.com/max-otc/crx-erdos-885) |
| [#886](https://www.erdosproblems.com/886) | [`886/`](886/) | [max-otc/crx-erdos-886](https://github.com/max-otc/crx-erdos-886) |
| [#887](https://www.erdosproblems.com/887) | [`887/`](887/) | [max-otc/crx-erdos-887](https://github.com/max-otc/crx-erdos-887) |
| [#935](https://www.erdosproblems.com/935) | [`conditional/935/`](conditional/935/) | [max-otc/crx-erdos-935](https://github.com/max-otc/crx-erdos-935) |
| [#936](https://www.erdosproblems.com/936) | [`formalisations/936/`](formalisations/936/) | [max-otc/crx-erdos-936](https://github.com/max-otc/crx-erdos-936) |
| [#977](https://www.erdosproblems.com/977) | [`977/`](977/) | [max-otc/crx-erdos-977](https://github.com/max-otc/crx-erdos-977) |
| [#1162](https://www.erdosproblems.com/1162) | [`1162/`](1162/) | [max-otc/crx-erdos-1162](https://github.com/max-otc/crx-erdos-1162) |
| RHShortPrimes | [`conditional/rh-short-primes/`](conditional/rh-short-primes/) | [max-otc/rh-short-primes](https://github.com/max-otc/rh-short-primes) |
