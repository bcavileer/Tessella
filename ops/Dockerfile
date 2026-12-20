FROM ubuntu:24.04 AS build
ARG DEBIAN_FRONTEND=noninteractive
COPY --from=workload build-packages.txt /tmp/workload-build-packages.txt
RUN apt-get update \
    && apt-get install -y --no-install-recommends build-essential \
    && xargs -r -a /tmp/workload-build-packages.txt \
        apt-get install -y --no-install-recommends \
    && rm -rf /var/lib/apt/lists/*
COPY --from=workload . /src
RUN make -C /src clean && make -C /src install PREFIX=/opt/workload

FROM ubuntu:24.04
ARG DEBIAN_FRONTEND=noninteractive
ARG GIT_SHA=unknown
LABEL org.opencontainers.image.revision="${GIT_SHA}"
LABEL org.opencontainers.image.description="AWS Batch independent shard runner"
COPY --from=workload runtime-packages.txt /tmp/workload-runtime-packages.txt
RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        bash ca-certificates coreutils curl grep gawk gzip python3 unzip \
    && xargs -r -a /tmp/workload-runtime-packages.txt \
        apt-get install -y --no-install-recommends \
    && rm -rf /var/lib/apt/lists/*
RUN set -eux; \
    curl -fsSL "https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip" -o /tmp/awscliv2.zip; \
    unzip -q /tmp/awscliv2.zip -d /tmp; \
    /tmp/aws/install; \
    rm -rf /tmp/aws /tmp/awscliv2.zip
COPY --from=build /opt/workload /opt/workload
COPY worker.sh /opt/ops/worker.sh
RUN chmod 0555 /opt/ops/worker.sh && printf 'build_sha=%s\n' "$GIT_SHA"
ENV BUILD_SHA="${GIT_SHA}" PATH="/opt/workload/bin:${PATH}"
WORKDIR /opt/workload/bin
CMD ["/opt/ops/worker.sh"]
