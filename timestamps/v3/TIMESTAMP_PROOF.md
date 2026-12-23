# Cryptographic Timestamp Proof — paper_gw-tides-cosmology-neutron-stars (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_gw-tides-cosmology-neutron-stars (v3)`
- **Proof Package Generated:** `2026-12-23 03:20:34 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ec12cf728d9f5a624683017e1e834beb40b401703ef8ee65a6afd83605f82981`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:20:28 UTC** (signed by DigiCert, serial `0x29A1BD8D2753CE865AAE04FCA0D31F69`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `gw_tides_cosmology_neutron_stars_v3_frozen.pdf` | 829,323 | `5708f3c00005f3395197f42ff3d64e4388031fafe6a313cbb08ef1a2ca3ca5f3` |
| `gw_tides_cosmology_neutron_stars_v3.tex` | 120,985 | `369469f32a5c3a75153be3c17f7d18f174aca8960cf9b066bdcecaf919b53f64` |
| `gw_tides_cosmology_neutron_stars_v3_source.zip` | 43,459 | `96073b80d9d5c7a88a97dacb88514d96eecfa02ed074c5b603bad663196ed103` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ec12cf728d9f5a624683017e1e834beb40b401703ef8ee65a6afd83605f82981`) at **`2026-12-23 03:20:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `gw_tides_cosmology_neutron_stars_v3_frozen.pdf.tsr` certifies `gw_tides_cosmology_neutron_stars_v3_frozen.pdf` (SHA-256 `5708f3c00005f3395197f42ff3d64e4388031fafe6a313cbb08ef1a2ca3ca5f3`) at **`2026-12-23 03:20:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ec12cf728d9f5a624683017e1e834beb40b401703ef8ee65a6afd83605f82981`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `gw_tides_cosmology_neutron_stars_v3_frozen.pdf.ots` certifies `gw_tides_cosmology_neutron_stars_v3_frozen.pdf` (SHA-256 `5708f3c00005f3395197f42ff3d64e4388031fafe6a313cbb08ef1a2ca3ca5f3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550557
- **GitHub:** https://github.com/david44hello/paper_gw-tides-cosmology-neutron-stars/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550557`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_gw-tides-cosmology-neutron-stars/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_gw-tides-cosmology-neutron-stars`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `gw_tides_cosmology_neutron_stars_v3_frozen.pdf` and `gw_tides_cosmology_neutron_stars_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
