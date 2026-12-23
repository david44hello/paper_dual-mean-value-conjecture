# Cryptographic Timestamp Proof — paper_dual-mean-value-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dual-mean-value-conjecture (v3)`
- **Proof Package Generated:** `2026-12-23 02:36:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a8c513316758b8e08f820b68736e71a89f42f48aa07d3dfbbbcea2f17ebbf7d8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:36:11 UTC** (signed by DigiCert, serial `0x587D484876CFD7509914CF02AA1E1270`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `asymptotic_dual_smale_constant_1_v3_frozen.pdf` | 605,609 | `e97f3dc4638f2b251d32eeb588106b3a8e313be27390d7a2e6b444358f5aa16b` |
| `asymptotic_dual_smale_constant_1_v3.tex` | 132,609 | `a60e228e756cd5c16102d839cc74e3f4bde5ce92ee6df9390121048a78fba43a` |
| `asymptotic_dual_smale_constant_1_expanded_v3_frozen.pdf` | 679,133 | `6228bf29b0781fd2a9f9b6bd98c10fa491bc026b2c50dd40cc65649b983c0b85` |
| `asymptotic_dual_smale_constant_1_expanded_v3.tex` | 165,549 | `d825be352412ddabff51e6c9c2fc7a3edc8039e08d1958916191a38bfdcd7076` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a8c513316758b8e08f820b68736e71a89f42f48aa07d3dfbbbcea2f17ebbf7d8`) at **`2026-12-23 02:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `asymptotic_dual_smale_constant_1_v3_frozen.pdf.tsr` certifies `asymptotic_dual_smale_constant_1_v3_frozen.pdf` (SHA-256 `e97f3dc4638f2b251d32eeb588106b3a8e313be27390d7a2e6b444358f5aa16b`) at **`2026-12-23 02:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a8c513316758b8e08f820b68736e71a89f42f48aa07d3dfbbbcea2f17ebbf7d8`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `asymptotic_dual_smale_constant_1_v3_frozen.pdf.ots` certifies `asymptotic_dual_smale_constant_1_v3_frozen.pdf` (SHA-256 `e97f3dc4638f2b251d32eeb588106b3a8e313be27390d7a2e6b444358f5aa16b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549399
- **GitHub:** https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549399`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_dual-mean-value-conjecture/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_dual-mean-value-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_dual-mean-value-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `asymptotic_dual_smale_constant_1_v3_frozen.pdf` and `asymptotic_dual_smale_constant_1_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
